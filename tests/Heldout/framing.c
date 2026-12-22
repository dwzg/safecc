/*
 * Serial packet protocol: frames delimited by FLAG bytes with escape
 * stuffing, a header (type, sequence, length) and a Fletcher-16 checksum.
 * The receiver is a byte-driven state machine that recovers from noise,
 * truncation and corruption, and detects lost and repeated packets.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define FLAG 0x7E
#define ESC  0x7D
#define ESC_XOR 0x20

#define HDR_LEN     3
#define CSUM_LEN    2
#define MAX_PAYLOAD 32
#define MAX_FRAME   (HDR_LEN + MAX_PAYLOAD + CSUM_LEN)

enum pkt_type { PKT_DATA = 1, PKT_ACK = 2, PKT_STATUS = FLAG };

typedef struct {
    uint16_t a, b;
} fletcher_t;

static void fletcher_add(fletcher_t *f, uint8_t byte)
{
    f->a = (uint16_t)((f->a + byte) % 255);
    f->b = (uint16_t)((f->b + f->a) % 255);
}

/* ---- transmit side: writes into a simulated wire ---- */

struct wire {
    uint8_t bytes[1024];
    size_t  len;
};

static void wire_raw(struct wire *w, uint8_t b)
{
    if (w->len < sizeof w->bytes)
        w->bytes[w->len++] = b;
}

static void wire_stuffed(struct wire *w, uint8_t b)
{
    if (b == FLAG || b == ESC) {
        wire_raw(w, ESC);
        b ^= ESC_XOR;
    }
    wire_raw(w, b);
}

static void send_packet(struct wire *w, enum pkt_type type, uint8_t seq,
                        const void *data, uint8_t len)
{
    const uint8_t *p = data;
    const uint8_t header[HDR_LEN] = { (uint8_t)type, seq, len };
    fletcher_t f = { 0, 0 };

    wire_raw(w, FLAG);
    for (int i = 0; i < HDR_LEN; i++) {
        fletcher_add(&f, header[i]);
        wire_stuffed(w, header[i]);
    }
    for (int i = 0; i < len; i++) {
        fletcher_add(&f, p[i]);
        wire_stuffed(w, p[i]);
    }
    wire_stuffed(w, (uint8_t)f.a);
    wire_stuffed(w, (uint8_t)f.b);
    wire_raw(w, FLAG);
}

/* ---- receive side ---- */

struct receiver;
typedef void (*packet_cb)(struct receiver *rx, uint8_t type,
                          const uint8_t *payload, uint8_t len);

struct receiver {
    enum { RX_HUNT, RX_DATA, RX_ESCAPED } state;
    uint8_t   buf[MAX_FRAME];
    size_t    len;
    uint8_t   expected_seq;
    packet_cb deliver;
    void     *user;
    struct {
        unsigned good, bad_sum, bad_len, overrun, duplicate, lost;
    } n;
};

static void end_of_frame(struct receiver *rx)
{
    if (rx->len == 0)
        return;                     /* back-to-back flags */
    if (rx->len < HDR_LEN + CSUM_LEN || rx->buf[2] != rx->len - HDR_LEN - CSUM_LEN) {
        rx->n.bad_len++;
        return;
    }

    fletcher_t f = { 0, 0 };
    size_t body = rx->len - CSUM_LEN;
    for (size_t i = 0; i < body; i++)
        fletcher_add(&f, rx->buf[i]);
    if (f.a != rx->buf[body] || f.b != rx->buf[body + 1]) {
        rx->n.bad_sum++;
        return;
    }

    uint8_t ahead = (uint8_t)(rx->buf[1] - rx->expected_seq);
    if (ahead >= 128) {             /* behind us: seen before */
        rx->n.duplicate++;
        return;
    }
    rx->n.lost += ahead;
    rx->n.good++;
    rx->expected_seq = (uint8_t)(rx->buf[1] + 1);
    rx->deliver(rx, rx->buf[0], rx->buf + HDR_LEN, rx->buf[2]);
}

static void receive_byte(struct receiver *rx, uint8_t b)
{
    if (b == FLAG) {
        if (rx->state == RX_DATA)
            end_of_frame(rx);
        rx->state = RX_DATA;
        rx->len = 0;
        return;
    }
    switch (rx->state) {
    case RX_HUNT:
        return;
    case RX_DATA:
        if (b == ESC) {
            rx->state = RX_ESCAPED;
            return;
        }
        break;
    case RX_ESCAPED:
        b ^= ESC_XOR;
        rx->state = RX_DATA;
        break;
    }
    if (rx->len == MAX_FRAME) {
        rx->n.overrun++;
        rx->state = RX_HUNT;
        return;
    }
    rx->buf[rx->len++] = b;
}

static void on_packet(struct receiver *rx, uint8_t type, const uint8_t *p, uint8_t len)
{
    uint32_t *digest = rx->user;
    *digest = *digest * 31 + type;
    while (len--)
        *digest = *digest * 31 + *p++;
}

int main(void)
{
    static struct wire w;
    uint32_t digest = 0;
    struct receiver rx = { .state = RX_HUNT, .deliver = on_packet, .user = &digest };
    static const uint8_t nasty[] = { FLAG, ESC, 0x00, FLAG ^ ESC_XOR, ESC, 0xFF, FLAG };
    uint8_t ramp[MAX_PAYLOAD];

    for (int i = 0; i < MAX_PAYLOAD; i++)
        ramp[i] = (uint8_t)(i * 9 + 100);

    for (uint8_t i = 0; i < 5; i++)
        wire_raw(&w, (uint8_t)(0x55 + i));          /* line noise */
    send_packet(&w, PKT_DATA, 0, nasty, sizeof nasty);
    send_packet(&w, PKT_STATUS, 1, NULL, 0);
    send_packet(&w, PKT_DATA, 1, nasty, 3);         /* repeated */
    size_t mark = w.len;
    send_packet(&w, PKT_DATA, 2, ramp, MAX_PAYLOAD);
    w.bytes[mark + 9] ^= 0x04;                      /* corrupted */
    send_packet(&w, PKT_DATA, 3, ramp, MAX_PAYLOAD);
    send_packet(&w, PKT_DATA, 4, ramp, 20);
    w.len -= 7;                                     /* cut short */
    send_packet(&w, PKT_ACK, 5, ramp, 1);
    for (int i = 0; i < 60; i++)
        wire_raw(&w, 0x11);                         /* babble */
    send_packet(&w, PKT_ACK, 6, ramp + 1, 2);

    for (size_t i = 0; i < w.len; i++)
        receive_byte(&rx, w.bytes[i]);

    if (rx.n.good != 5 || rx.n.duplicate != 1 || rx.n.bad_sum != 1)
        return 1;
    if (rx.n.bad_len != 1 || rx.n.overrun != 1 || rx.n.lost != 2)
        return 2;
    return (int)((digest + w.len) % 120) + 3;
}
