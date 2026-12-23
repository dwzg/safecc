/* HDLC-like link layer: byte stuffing, FCS-16 and a stop-and-wait
 * retransmission scheme with modulo-8 sequence numbers. */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define HDLC_FLAG   0x7E
#define HDLC_ESC    0x7D
#define HDLC_XOR    0x20
#define FCS_INIT    0xFFFFu
#define FCS_GOOD    0xF0B8u
#define MAX_PAYLOAD 96

/* control field */
#define CTL_I(ns)   ((uint8_t)(((ns) & 7) << 1))
#define CTL_RR(nr)  ((uint8_t)((((nr) & 7) << 5) | 0x01))
#define CTL_IS_I(c) (((c) & 1) == 0)
#define CTL_NS(c)   (((c) >> 1) & 7)
#define CTL_NR(c)   (((c) >> 5) & 7)

typedef void (*frame_cb)(void *ctx, const uint8_t *frame, size_t len);

typedef struct HdlcRx {
    enum { RX_HUNT, RX_DATA, RX_ESCAPED } state;
    uint16_t fcs;
    size_t   len;
    uint8_t  buf[MAX_PAYLOAD + 4];
    frame_cb on_frame;
    void    *ctx;
    unsigned bad_fcs, aborts, too_long;
} HdlcRx;

static uint16_t fcs_update(uint16_t fcs, uint8_t byte)
{
    /* the usual table-free form for the reflected polynomial 0x8408 */
    byte = (uint8_t)(byte ^ (fcs & 0xFF));
    byte = (uint8_t)(byte ^ (byte << 4));
    return (uint16_t)((((uint16_t)byte << 8) | (fcs >> 8))
                      ^ (uint8_t)(byte >> 4) ^ ((uint16_t)byte << 3));
}

static size_t stuff_byte(uint8_t *out, size_t pos, uint8_t b)
{
    if (b == HDLC_FLAG || b == HDLC_ESC || b < 0x20) {
        out[pos++] = HDLC_ESC;
        b ^= HDLC_XOR;
    }
    out[pos++] = b;
    return pos;
}

/* Returns the number of bytes on the wire.  `out` must hold 2*(len+4)+2. */
static size_t hdlc_encode(uint8_t *out, uint8_t addr, uint8_t ctl,
                          const uint8_t *data, size_t len)
{
    uint16_t fcs = FCS_INIT;
    size_t pos = 0;

    out[pos++] = HDLC_FLAG;
    fcs = fcs_update(fcs, addr);
    pos = stuff_byte(out, pos, addr);
    fcs = fcs_update(fcs, ctl);
    pos = stuff_byte(out, pos, ctl);
    for (size_t i = 0; i < len; i++) {
        fcs = fcs_update(fcs, data[i]);
        pos = stuff_byte(out, pos, data[i]);
    }
    fcs = (uint16_t)~fcs;
    pos = stuff_byte(out, pos, (uint8_t)(fcs & 0xFF));
    pos = stuff_byte(out, pos, (uint8_t)(fcs >> 8));
    out[pos++] = HDLC_FLAG;
    return pos;
}

static void rx_reset(HdlcRx *rx)
{
    rx->fcs = FCS_INIT;
    rx->len = 0;
}

static void rx_store(HdlcRx *rx, uint8_t b)
{
    if (rx->len == sizeof rx->buf) {
        rx->too_long++;
        rx->state = RX_HUNT;
        return;
    }
    rx->buf[rx->len++] = b;
    rx->fcs = fcs_update(rx->fcs, b);
}

static void hdlc_input(HdlcRx *rx, uint8_t b)
{
    switch (rx->state) {
    case RX_HUNT:
        if (b == HDLC_FLAG) {
            rx_reset(rx);
            rx->state = RX_DATA;
        }
        break;

    case RX_DATA:
        if (b == HDLC_FLAG) {
            if (rx->len >= 4) {
                if (rx->fcs == FCS_GOOD)
                    rx->on_frame(rx->ctx, rx->buf, rx->len - 2);
                else
                    rx->bad_fcs++;
            }
            rx_reset(rx);
        } else if (b == HDLC_ESC) {
            rx->state = RX_ESCAPED;
        } else {
            rx_store(rx, b);
        }
        break;

    case RX_ESCAPED:
        if (b == HDLC_FLAG) {           /* abort sequence */
            rx->aborts++;
            rx_reset(rx);
            rx->state = RX_DATA;
        } else {
            rx->state = RX_DATA;
            rx_store(rx, b ^ HDLC_XOR);
        }
        break;
    }
}

/* ------------------------------------------------------------------ */

typedef struct Station Station;

typedef struct Wire {
    uint32_t rng;
    unsigned error_per_1024;
    unsigned long bytes;
    unsigned flipped;
    Station *to;
} Wire;

struct Station {
    uint8_t  addr;
    HdlcRx   rx;
    Wire    *out;
    uint8_t  vs, vr;            /* send / receive state variables */
    bool     awaiting_ack;
    unsigned retransmits, duplicates;
    uint32_t delivered_sum;
    size_t   delivered;
};

static uint32_t xorshift(uint32_t *s)
{
    uint32_t x = *s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return *s = x;
}

static void wire_send(Wire *w, const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; i++) {
        uint8_t b = p[i];
        uint32_t r = xorshift(&w->rng);
        if ((r & 1023) < w->error_per_1024) {
            b ^= (uint8_t)(1u << ((r >> 10) & 7));
            w->flipped++;
        }
        w->bytes++;
        hdlc_input(&w->to->rx, b);
    }
}

static void station_frame(void *ctx, const uint8_t *f, size_t len)
{
    Station *st = ctx;
    uint8_t ctl = f[1];

    if (f[0] != st->addr)
        return;
    if (CTL_IS_I(ctl)) {
        if (CTL_NS(ctl) == st->vr) {
            for (size_t i = 2; i < len; i++) {
                st->delivered_sum = st->delivered_sum * 31u + f[i];
                st->delivered++;
            }
            st->vr = (st->vr + 1) & 7;
        } else {
            st->duplicates++;
        }
        uint8_t reply[16];
        size_t n = hdlc_encode(reply, (uint8_t)(st->addr ^ 2), CTL_RR(st->vr), NULL, 0);
        wire_send(st->out, reply, n);
    } else if (CTL_NR(ctl) == ((st->vs + 1) & 7)) {
        st->vs = (st->vs + 1) & 7;
        st->awaiting_ack = false;
    }
}

static void station_init(Station *st, uint8_t addr, Wire *out)
{
    *st = (Station){ .addr = addr, .out = out };
    st->rx.state = RX_HUNT;
    st->rx.on_frame = station_frame;
    st->rx.ctx = st;
}

static bool station_send(Station *st, const uint8_t *data, size_t len)
{
    uint8_t wirebuf[2 * (MAX_PAYLOAD + 4) + 2];
    size_t n;

    n = hdlc_encode(wirebuf, (uint8_t)(st->addr ^ 2), CTL_I(st->vs), data, len);
    st->awaiting_ack = true;
    for (int attempt = 0; attempt < 25; attempt++) {
        if (attempt > 0)
            st->retransmits++;
        wire_send(st->out, wirebuf, n);     /* the ack arrives synchronously */
        if (!st->awaiting_ack)
            return true;
    }
    return false;
}

int main(void)
{
    static Station a, b;
    static Wire ab, ba;
    uint32_t want = 0;
    size_t total = 0;
    int failures = 0;

    ab = (Wire){ .rng = 0x1234567u, .error_per_1024 = 4, .to = &b };
    ba = (Wire){ .rng = 0x89ABCDEu, .error_per_1024 = 6, .to = &a };
    station_init(&a, 0x01, &ab);
    station_init(&b, 0x03, &ba);

    for (unsigned msg = 0; msg < 60; msg++) {
        uint8_t data[MAX_PAYLOAD];
        size_t len = 1 + (msg * 29) % MAX_PAYLOAD;
        for (size_t i = 0; i < len; i++)
            data[i] = (uint8_t)(msg * 7 + i * i + 0x70);
        if (!station_send(&a, data, len)) {
            failures++;
            continue;
        }
        for (size_t i = 0; i < len; i++)
            want = want * 31u + data[i];
        total += len;
    }

    if (failures || b.delivered != total || b.delivered_sum != want)
        return 250;

    /* FCS-16/X-25 of the classic check string */
    uint16_t crc = FCS_INIT;
    for (const char *s = "123456789"; *s; s++)
        crc = fcs_update(crc, (uint8_t)*s);
    crc = (uint16_t)~crc;
    if (crc != 0x906E)
        return 249;

    uint32_t mix = want ^ (uint32_t)(ab.bytes * 3 + ba.bytes);
    mix = mix * 33 + a.retransmits;
    mix = mix * 33 + b.duplicates;
    mix = mix * 33 + a.rx.bad_fcs + b.rx.bad_fcs;
    mix = mix * 33 + b.rx.aborts + b.rx.too_long + ab.flipped;
    return (int)(mix % 240u) + 1;
}
