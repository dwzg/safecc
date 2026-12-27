/*
 * tlv_cert.c - strict parser for a small DER style certificate format
 *
 * Threat model: the input is attacker controlled. Every read goes through a
 * reader_t, no pointer is ever formed outside of the input, and all length
 * arithmetic is checked before use. Anything not explicitly allowed is
 * rejected.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ---- Errors -------------------------------------------------------------- */

typedef enum {
    CERT_OK = 0,
    CERT_ERR_TRUNCATED,
    CERT_ERR_LENGTH_ENCODING,
    CERT_ERR_UNEXPECTED_TAG,
    CERT_ERR_TRAILING_DATA,
    CERT_ERR_INTEGER,
    CERT_ERR_VERSION,
    CERT_ERR_NAME,
    CERT_ERR_VALIDITY,
    CERT_ERR_EXTENSION,
    CERT_ERR_DUPLICATE,
    CERT_ERR_KEY
} cert_err_t;

#define CHECK(expr)                       \
    do {                                  \
        cert_err_t err_ = (expr);         \
        if (err_ != CERT_OK) {            \
            return err_;                  \
        }                                 \
    } while (0)

/* ---- Reader -------------------------------------------------------------- */

typedef struct {
    const uint8_t *ptr;
    size_t         remaining;
} reader_t;

static cert_err_t reader_u8(reader_t *r, uint8_t *out)
{
    if (r->remaining < 1) {
        return CERT_ERR_TRUNCATED;
    }
    *out = r->ptr[0];
    r->ptr += 1;
    r->remaining -= 1;
    return CERT_OK;
}

static cert_err_t reader_slice(reader_t *r, size_t len, reader_t *out)
{
    if (len > r->remaining) {
        return CERT_ERR_TRUNCATED;
    }
    out->ptr = r->ptr;
    out->remaining = len;
    r->ptr += len;
    r->remaining -= len;
    return CERT_OK;
}

static bool reader_done(const reader_t *r)
{
    return r->remaining == 0;
}

/* ---- TLV ----------------------------------------------------------------- */

enum {
    TAG_BOOLEAN  = 0x01,
    TAG_INTEGER  = 0x02,
    TAG_OCTETS   = 0x04,
    TAG_UTF8     = 0x0C,
    TAG_TIME     = 0x18,
    TAG_SEQUENCE = 0x30,
    TAG_EXTS     = 0xA3
};

/* Only definite lengths of up to two bytes, in their minimal form. */
static cert_err_t read_length(reader_t *r, size_t *out)
{
    uint8_t first, hi, lo;

    CHECK(reader_u8(r, &first));
    if (first < 0x80) {
        *out = first;
        return CERT_OK;
    }
    switch (first) {
    case 0x81:
        CHECK(reader_u8(r, &lo));
        if (lo < 0x80) {
            return CERT_ERR_LENGTH_ENCODING;
        }
        *out = lo;
        return CERT_OK;
    case 0x82:
        CHECK(reader_u8(r, &hi));
        CHECK(reader_u8(r, &lo));
        if (hi == 0) {
            return CERT_ERR_LENGTH_ENCODING;
        }
        *out = ((size_t)hi << 8) | lo;
        return CERT_OK;
    default:
        return CERT_ERR_LENGTH_ENCODING;
    }
}

static cert_err_t read_tlv(reader_t *r, uint8_t expected_tag, reader_t *body)
{
    uint8_t tag;
    size_t len;

    CHECK(reader_u8(r, &tag));
    if (tag != expected_tag) {
        return CERT_ERR_UNEXPECTED_TAG;
    }
    CHECK(read_length(r, &len));
    return reader_slice(r, len, body);
}

static cert_err_t read_uint32(reader_t *r, uint32_t *out)
{
    reader_t body;
    uint32_t v = 0;
    uint8_t b;

    CHECK(read_tlv(r, TAG_INTEGER, &body));
    if (body.remaining == 0) {
        return CERT_ERR_INTEGER;
    }
    if (body.ptr[0] & 0x80) {                 /* negative */
        return CERT_ERR_INTEGER;
    }
    if (body.remaining > 1 && body.ptr[0] == 0) {
        if (!(body.ptr[1] & 0x80)) {          /* not minimal */
            return CERT_ERR_INTEGER;
        }
        CHECK(reader_u8(&body, &b));
    }
    if (body.remaining > sizeof v) {
        return CERT_ERR_INTEGER;
    }
    while (!reader_done(&body)) {
        CHECK(reader_u8(&body, &b));
        v = (v << 8) | b;
    }
    *out = v;
    return CERT_OK;
}

/* ---- Certificate --------------------------------------------------------- */

#define MAX_NAME 16

typedef struct {
    uint32_t version;
    uint32_t serial;
    char     subject[MAX_NAME + 1];
    uint32_t not_before;        /* yyyymmdd */
    uint32_t not_after;
    reader_t key;               /* borrowed from the input */
    uint32_t ext_seen;
    uint32_t path_len;
    bool     is_ca;
} cert_t;

static cert_err_t parse_name(reader_t *r, char out[MAX_NAME + 1])
{
    reader_t body;
    size_t i;

    CHECK(read_tlv(r, TAG_UTF8, &body));
    if (body.remaining == 0 || body.remaining > MAX_NAME) {
        return CERT_ERR_NAME;
    }
    for (i = 0; i < body.remaining; i++) {
        uint8_t c = body.ptr[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c >= '0' && c <= '9') || c == '.' || c == '-';
        if (!ok) {                            /* also stops embedded zeros */
            return CERT_ERR_NAME;
        }
        out[i] = (char)c;
    }
    out[i] = '\0';
    return CERT_OK;
}

static cert_err_t parse_date(reader_t *r, uint32_t *out)
{
    reader_t body;
    uint32_t v = 0;
    uint32_t month, day;

    CHECK(read_tlv(r, TAG_TIME, &body));
    if (body.remaining != 8) {
        return CERT_ERR_VALIDITY;
    }
    for (size_t i = 0; i < 8; i++) {
        uint8_t c = body.ptr[i];
        if (c < '0' || c > '9') {
            return CERT_ERR_VALIDITY;
        }
        v = v * 10 + (uint32_t)(c - '0');
    }
    month = v / 100 % 100;
    day = v % 100;
    if (month < 1 || month > 12 || day < 1 || day > 31) {
        return CERT_ERR_VALIDITY;
    }
    *out = v;
    return CERT_OK;
}

static cert_err_t parse_extension(reader_t *exts, cert_t *cert)
{
    reader_t ext, value;
    uint32_t id;
    uint8_t flag;

    CHECK(read_tlv(exts, TAG_SEQUENCE, &ext));
    CHECK(read_uint32(&ext, &id));
    if (id >= 32) {
        return CERT_ERR_EXTENSION;
    }
    if (cert->ext_seen & (UINT32_C(1) << id)) {
        return CERT_ERR_DUPLICATE;
    }
    cert->ext_seen |= UINT32_C(1) << id;

    switch (id) {
    case 19:                                  /* basic constraints */
        CHECK(read_tlv(&ext, TAG_BOOLEAN, &value));
        CHECK(reader_u8(&value, &flag));
        if (!reader_done(&value) || (flag != 0x00 && flag != 0xFF)) {
            return CERT_ERR_EXTENSION;
        }
        cert->is_ca = flag == 0xFF;
        if (!reader_done(&ext)) {
            CHECK(read_uint32(&ext, &cert->path_len));
        }
        break;
    default:                                  /* unknown, opaque */
        CHECK(read_tlv(&ext, TAG_OCTETS, &value));
        break;
    }
    return reader_done(&ext) ? CERT_OK : CERT_ERR_TRAILING_DATA;
}

static cert_err_t cert_parse(cert_t *cert, const uint8_t *data, size_t len)
{
    reader_t input = { data, len };
    reader_t seq, validity, exts;

    *cert = (cert_t){ 0 };

    CHECK(read_tlv(&input, TAG_SEQUENCE, &seq));
    if (!reader_done(&input)) {
        return CERT_ERR_TRAILING_DATA;
    }

    CHECK(read_uint32(&seq, &cert->version));
    if (cert->version != 2) {
        return CERT_ERR_VERSION;
    }
    CHECK(read_uint32(&seq, &cert->serial));
    CHECK(parse_name(&seq, cert->subject));

    CHECK(read_tlv(&seq, TAG_SEQUENCE, &validity));
    CHECK(parse_date(&validity, &cert->not_before));
    CHECK(parse_date(&validity, &cert->not_after));
    if (!reader_done(&validity)) {
        return CERT_ERR_TRAILING_DATA;
    }
    if (cert->not_before > cert->not_after) {
        return CERT_ERR_VALIDITY;
    }

    CHECK(read_tlv(&seq, TAG_OCTETS, &cert->key));
    if (cert->key.remaining != 16) {
        return CERT_ERR_KEY;
    }

    if (!reader_done(&seq)) {
        CHECK(read_tlv(&seq, TAG_EXTS, &exts));
        while (!reader_done(&exts)) {
            CHECK(parse_extension(&exts, cert));
        }
    }
    return reader_done(&seq) ? CERT_OK : CERT_ERR_TRAILING_DATA;
}

/* ---- Tests --------------------------------------------------------------- */

static const uint8_t test_cert[] = {
    0x30, 0x4D,
    0x02, 0x01, 0x02,                                     /*  2 version   */
    0x02, 0x05, 0x00, 0xDE, 0xAD, 0xBE, 0xEF,             /*  5 serial    */
    0x0C, 0x08, 'c', 'a', '.', 'l', 'o', 'c', 'a', 'l',   /* 12 subject   */
    0x30, 0x14,                                           /* 22 validity  */
    0x18, 0x08, '2', '0', '2', '4', '0', '1', '0', '1',
    0x18, 0x08, '2', '0', '3', '3', '1', '2', '3', '1',
    0x04, 0x10,                                           /* 44 key       */
    0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF,
    0xFE, 0xDC, 0xBA, 0x98, 0x76, 0x54, 0x32, 0x10,
    0xA3, 0x0F,                                           /* 62 exts      */
    0x30, 0x09, 0x02, 0x01, 0x13, 0x01, 0x01, 0xFF, 0x02, 0x01, 0x03,
    0x30, 0x02, 0x02, 0x00            /* 75: broken, its id has no bytes */
};

typedef struct {
    size_t     offset;
    uint8_t    value;
    cert_err_t expected;
} mutation_t;

static const mutation_t mutations[] = {
    {  0, 0x31, CERT_ERR_UNEXPECTED_TAG  },
    {  1, 0x40, CERT_ERR_TRAILING_DATA   },
    {  1, 0x80, CERT_ERR_LENGTH_ENCODING },
    {  1, 0x7F, CERT_ERR_TRUNCATED       },
    {  4, 0x01, CERT_ERR_VERSION         },
    {  7, 0x01, CERT_ERR_INTEGER         },
    {  7, 0x80, CERT_ERR_INTEGER         },
    { 16, '/',  CERT_ERR_NAME            },
    { 14, 0x00, CERT_ERR_NAME            },
    { 27, '9',  CERT_ERR_VALIDITY        },
    { 30, 'x',  CERT_ERR_VALIDITY        },
};

int main(void)
{
    uint8_t buf[sizeof test_cert];
    cert_t cert;
    uint32_t acc = 0;
    size_t i, k;

    /* as shipped: the integer in the last extension is empty */
    if (cert_parse(&cert, test_cert, sizeof test_cert) != CERT_ERR_INTEGER) {
        return 1;
    }
    /* without the last extension everything is fine */
    for (i = 0; i < sizeof buf; i++) {
        buf[i] = test_cert[i];
    }
    buf[1] = 0x49;
    buf[63] = 0x0B;
    if (cert_parse(&cert, buf, sizeof buf - 4) != CERT_OK) {
        return 2;
    }
    if (!cert.is_ca || cert.path_len != 3 || cert.serial != UINT32_C(0xDEADBEEF)) {
        return 3;
    }
    for (i = 0; i < cert.key.remaining; i++) {
        acc = acc * 31 + cert.key.ptr[i];
    }
    for (i = 0; cert.subject[i] != '\0'; i++) {
        acc = acc * 31 + (uint8_t)cert.subject[i];
    }
    acc ^= cert.not_before ^ cert.not_after;

    for (k = 0; k < sizeof mutations / sizeof mutations[0]; k++) {
        uint8_t saved = buf[mutations[k].offset];
        cert_err_t got;

        buf[mutations[k].offset] = mutations[k].value;
        got = cert_parse(&cert, buf, sizeof buf - 4);
        buf[mutations[k].offset] = saved;
        if (got != mutations[k].expected) {
            return (int)(100 + k);
        }
        acc = acc * 31 + (uint32_t)got;
    }

    /* every proper prefix has to be refused, and no byte flip may crash */
    for (i = 0; i < sizeof buf - 4; i++) {
        if (cert_parse(&cert, buf, i) == CERT_OK) {
            return 4;
        }
        buf[i] ^= 0xFF;
        acc = acc * 31 + (uint32_t)cert_parse(&cert, buf, sizeof buf - 4);
        buf[i] ^= 0xFF;
    }
    return (int)((acc ^ (acc >> 8) ^ (acc >> 16)) & 0xFF);
}
