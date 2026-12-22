/* Bit-level packing of telemetry records into a byte buffer, MSB first.
 * Signed fields use zigzag coding and timestamps are delta coded with an
 * Elias-gamma style variable length. */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t *buf;
    size_t   cap;       /* bytes */
    size_t   bit;       /* position in bits */
    bool     fail;      /* sticky */
} bits_t;

static void put_bits(bits_t *b, uint32_t v, unsigned n)
{
    if (b->fail || b->bit + n > b->cap * CHAR_BIT) {
        b->fail = true;
        return;
    }
    while (n) {
        unsigned room = 8 - (unsigned)(b->bit & 7);
        unsigned take = n < room ? n : room;
        uint32_t chunk = (v >> (n - take)) & ((1u << take) - 1);
        uint8_t *p = &b->buf[b->bit >> 3];

        if (room == 8)
            *p = 0;
        *p |= (uint8_t)(chunk << (room - take));
        b->bit += take;
        n -= take;
    }
}

static uint32_t get_bits(bits_t *b, unsigned n)
{
    uint32_t v = 0;

    if (b->fail || b->bit + n > b->cap * CHAR_BIT) {
        b->fail = true;
        return 0;
    }
    while (n) {
        unsigned avail = 8 - (unsigned)(b->bit & 7);
        unsigned take = n < avail ? n : avail;
        uint32_t byte = b->buf[b->bit >> 3];

        v = v << take | (byte >> (avail - take) & ((1u << take) - 1));
        b->bit += take;
        n -= take;
    }
    return v;
}

static uint32_t zigzag(int32_t v)
{
    return v < 0 ? ~((uint32_t)v << 1) : (uint32_t)v << 1;
}

static int32_t unzigzag(uint32_t u)
{
    return u & 1 ? -(int32_t)(u >> 1) - 1 : (int32_t)(u >> 1);
}

/* Gamma code of v + 1: k zeros, then the k+1 significant bits. */
static void put_gamma(bits_t *b, uint32_t v)
{
    unsigned k = 0;
    v++;
    while (v >> k > 1)
        k++;
    put_bits(b, 0, k);
    put_bits(b, v, k + 1);
}

static uint32_t get_gamma(bits_t *b)
{
    unsigned k = 0;
    while (!b->fail && k < 31 && get_bits(b, 1) == 0)
        k++;
    return ((1u << k) | get_bits(b, k)) - 1;
}

typedef struct {
    uint32_t time;
    int16_t  temp;          /* tenths of a degree, -512..511 */
    uint16_t humidity;      /* 0..100 */
    int8_t   accel[3];
    bool     alarm;
} record_t;

static void write_record(bits_t *b, const record_t *r, uint32_t *last)
{
    put_gamma(b, r->time - *last);
    *last = r->time;
    put_bits(b, zigzag(r->temp), 10);
    put_bits(b, r->humidity, 7);
    put_bits(b, r->alarm, 1);
    if (r->accel[0] || r->accel[1] || r->accel[2]) {
        put_bits(b, 1, 1);
        for (int i = 0; i < 3; i++)
            put_bits(b, zigzag(r->accel[i]), 8);
    } else {
        put_bits(b, 0, 1);
    }
}

static record_t read_record(bits_t *b, uint32_t *last)
{
    record_t r = { 0 };

    r.time = *last += get_gamma(b);
    r.temp = (int16_t)unzigzag(get_bits(b, 10));
    r.humidity = (uint16_t)get_bits(b, 7);
    r.alarm = get_bits(b, 1);
    if (get_bits(b, 1))
        for (int i = 0; i < 3; i++)
            r.accel[i] = (int8_t)unzigzag(get_bits(b, 8));
    return r;
}

static bool same(const record_t *a, const record_t *b)
{
    return a->time == b->time && a->temp == b->temp && a->humidity == b->humidity
        && a->alarm == b->alarm && a->accel[0] == b->accel[0]
        && a->accel[1] == b->accel[1] && a->accel[2] == b->accel[2];
}

int main(void)
{
    static const record_t recs[] = {
        { 1000, 215,  45,  { 0, 0, 0 },       false },
        { 1001, 214,  46,  { 1, -1, 64 },     false },
        { 1002, -512, 100, { -128, 127, 0 },  true },
        { 1060, 511,  0,   { 0, 0, 0 },       false },
        { 1060, 0,    63,  { 0, 0, -3 },      true },
        { 90000, -1,  12,  { 0, 0, 0 },       false },
    };
    enum { NREC = sizeof recs / sizeof recs[0] };
    uint8_t buf[64];
    uint32_t last = 0, sum = 0;
    bits_t w = { .buf = buf, .cap = sizeof buf };

    for (int i = 0; i < NREC; i++)
        write_record(&w, &recs[i], &last);
    if (w.fail)
        return 1;

    size_t bytes = (w.bit + 7) / 8;
    bits_t r = { .buf = buf, .cap = bytes };
    last = 0;
    for (int i = 0; i < NREC; i++) {
        record_t got = read_record(&r, &last);
        if (!same(&got, &recs[i]))
            return 2;
    }
    if (r.fail || r.bit != w.bit)
        return 3;

    /* Reading on past the end must fail, and so must a short buffer. */
    get_bits(&r, 16);
    if (!r.fail)
        return 4;
    bits_t tiny = { .buf = (uint8_t[3]){ 0 }, .cap = 3 };
    last = 0;
    write_record(&tiny, &recs[1], &last);
    if (!tiny.fail)
        return 5;

    for (size_t i = 0; i < bytes; i++)
        sum = sum * 257 + buf[i];
    return (int)((sum ^ w.bit) % 119) + 6;
}
