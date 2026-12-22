/* Build and parse IPv4/UDP datagrams in a byte buffer, network byte order,
 * with the Internet checksum including the UDP pseudo-header.  Also parses
 * dotted-quad addresses and does longest-prefix route lookup. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define IP_HLEN    20
#define UDP_HLEN   8
#define PROTO_UDP  17

static void put16(uint8_t *p, uint16_t v) { p[0] = v >> 8; p[1] = v & 0xff; }
static void put32(uint8_t *p, uint32_t v) { put16(p, v >> 16); put16(p + 2, v & 0xffff); }
static uint16_t get16(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static uint32_t get32(const uint8_t *p) { return (uint32_t)get16(p) << 16 | get16(p + 2); }

static uint32_t sum_words(uint32_t acc, const uint8_t *p, size_t n)
{
    for (; n > 1; n -= 2, p += 2)
        acc += get16(p);
    if (n)
        acc += (uint32_t)*p << 8;
    return acc;
}

static uint16_t fold(uint32_t acc)
{
    while (acc >> 16)
        acc = (acc & 0xffff) + (acc >> 16);
    return (uint16_t)~acc;
}

static uint16_t udp_checksum(const uint8_t *ip, const uint8_t *udp, uint16_t len)
{
    uint32_t acc = sum_words(0, ip + 12, 8);        /* both addresses */
    acc += PROTO_UDP + len;
    return fold(sum_words(acc, udp, len));
}

static bool parse_addr(const char *s, uint32_t *out)
{
    uint32_t addr = 0;

    for (int part = 0; part < 4; part++) {
        unsigned v = 0;
        int digits = 0;
        while (*s >= '0' && *s <= '9' && digits < 4) {
            v = v * 10 + (unsigned)(*s++ - '0');
            digits++;
        }
        if (digits == 0 || digits > 3 || v > 255)
            return false;
        addr = addr << 8 | v;
        if (*s++ != (part < 3 ? '.' : '\0'))
            return false;
    }
    *out = addr;
    return true;
}

struct flow {
    uint32_t src, dst;
    uint16_t sport, dport;
};

static size_t build(uint8_t *pkt, const struct flow *f, uint16_t id,
                    const uint8_t *data, uint16_t n)
{
    uint8_t *udp = pkt + IP_HLEN;
    uint16_t ulen = (uint16_t)(UDP_HLEN + n);
    uint16_t total = (uint16_t)(IP_HLEN + ulen);
    uint16_t ck;

    pkt[0] = 4 << 4 | IP_HLEN / 4;
    pkt[1] = 0;
    put16(pkt + 2, total);
    put16(pkt + 4, id);
    put16(pkt + 6, 0x4000);             /* don't fragment */
    pkt[8] = 64;
    pkt[9] = PROTO_UDP;
    put16(pkt + 10, 0);
    put32(pkt + 12, f->src);
    put32(pkt + 16, f->dst);
    put16(pkt + 10, fold(sum_words(0, pkt, IP_HLEN)));

    put16(udp, f->sport);
    put16(udp + 2, f->dport);
    put16(udp + 4, ulen);
    put16(udp + 6, 0);
    for (uint16_t i = 0; i < n; i++)
        udp[UDP_HLEN + i] = data[i];
    ck = udp_checksum(pkt, udp, ulen);
    put16(udp + 6, ck ? ck : 0xffff);
    return total;
}

enum verdict { PKT_OK, PKT_SHORT, PKT_VERSION, PKT_IPSUM, PKT_TTL, PKT_PROTO, PKT_LEN, PKT_UDPSUM };

static enum verdict parse(const uint8_t *pkt, size_t n, struct flow *f,
                          const uint8_t **data, size_t *len)
{
    if (n < IP_HLEN)
        return PKT_SHORT;
    size_t hlen = (size_t)(pkt[0] & 15) * 4;
    size_t total = get16(pkt + 2);
    if (pkt[0] >> 4 != 4 || hlen < IP_HLEN)
        return PKT_VERSION;
    if (total > n || total < hlen + UDP_HLEN)
        return PKT_SHORT;
    if (fold(sum_words(0, pkt, hlen)) != 0)
        return PKT_IPSUM;
    if (pkt[8] == 0)
        return PKT_TTL;
    if (pkt[9] != PROTO_UDP)
        return PKT_PROTO;

    const uint8_t *udp = pkt + hlen;
    uint16_t ulen = get16(udp + 4);
    if (ulen < UDP_HLEN || ulen > total - hlen)
        return PKT_LEN;
    if (get16(udp + 6) != 0 && udp_checksum(pkt, udp, ulen) != 0)
        return PKT_UDPSUM;

    *f = (struct flow){ get32(pkt + 12), get32(pkt + 16), get16(udp), get16(udp + 2) };
    *data = udp + UDP_HLEN;
    *len = ulen - UDP_HLEN;
    return PKT_OK;
}

/* A router's hop: decrement TTL and patch the checksum incrementally. */
static void forward(uint8_t *pkt)
{
    uint32_t acc = (uint16_t)~get16(pkt + 10);
    acc += (uint16_t)~get16(pkt + 8);
    pkt[8]--;
    acc += get16(pkt + 8);
    put16(pkt + 10, fold(acc));
}

static const struct route { const char *net; int bits, port; } routes[] = {
    { "0.0.0.0", 0, 1 }, { "10.0.0.0", 8, 2 }, { "10.20.0.0", 16, 3 },
    { "10.20.30.128", 25, 4 }, { "192.168.7.9", 32, 5 },
};

static int lookup(uint32_t dst)
{
    int best = -1, port = 0;
    for (size_t i = 0; i < sizeof routes / sizeof routes[0]; i++) {
        uint32_t net = 0, mask = routes[i].bits ? ~0u << (32 - routes[i].bits) : 0;
        if (parse_addr(routes[i].net, &net) && (dst & mask) == net && routes[i].bits > best) {
            best = routes[i].bits;
            port = routes[i].port;
        }
    }
    return port;
}

int main(void)
{
    static const uint8_t body[] = { 'p', 'i', 'n', 'g', ' ', 0xff, 0x80 };
    static const char *const dsts[] = { "10.20.30.200", "10.20.30.4", "10.9.9.9", "192.168.7.9", "8.8.4.4" };
    uint8_t pkt[64];
    struct flow f = { .sport = 5353, .dport = 53 }, g;
    const uint8_t *data;
    size_t len;
    uint32_t junk, digest = 0;

    if (parse_addr("1.2.3", &junk) || parse_addr("1.2.3.256", &junk)
        || parse_addr("1.2.3.4.", &junk) || parse_addr("1..2.3", &junk))
        return 1;
    if (!parse_addr("172.16.254.1", &f.src) || f.src != 0xAC10FE01)
        return 2;

    for (int i = 0; i < 5; i++) {
        parse_addr(dsts[i], &f.dst);
        size_t n = build(pkt, &f, (uint16_t)(0x1c46 + i), body, (uint16_t)(sizeof body - (unsigned)i));
        for (int hop = 0; hop <= i; hop++)
            forward(pkt);
        if (parse(pkt, n, &g, &data, &len) != PKT_OK || len != sizeof body - (size_t)i)
            return 3;
        if (g.src != f.src || g.dst != f.dst || g.dport != 53 || data[0] != 'p' || pkt[8] != 63 - i)
            return 4;
        digest = digest * 7 + get16(pkt + 10) + get16(pkt + 26) + (uint32_t)lookup(g.dst);

        pkt[n - 1] ^= 1;
        if (parse(pkt, n, &g, &data, &len) != PKT_UDPSUM || parse(pkt, n - 1, &g, &data, &len) != PKT_SHORT)
            return 5;
        pkt[13] ^= 0x10;
        if (parse(pkt, n, &g, &data, &len) != PKT_IPSUM)
            return 6;
    }
    return (int)(digest % 119) + 7;
}
