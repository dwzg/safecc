/*
 * udp_echo.c -- build, validate and answer IPv4/UDP datagrams, as the
 * smallest useful part of a userland stack. No sockets, the "wire" is a
 * buffer.
 */
#include <stddef.h>
#include <stdint.h>

#define IP_VERSION      4
#define IPPROTO_UDP     17
#define IP_DF           0x4000
#define IP_OFFMASK      0x1fff
#define MTU             576

struct ip_hdr {
    uint8_t  ver_ihl;
    uint8_t  tos;
    uint16_t len;
    uint16_t id;
    uint16_t off;
    uint8_t  ttl;
    uint8_t  proto;
    uint16_t sum;
    uint32_t src;
    uint32_t dst;
};

struct udp_hdr {
    uint16_t sport;
    uint16_t dport;
    uint16_t len;
    uint16_t sum;
};

_Static_assert(sizeof(struct ip_hdr) == 20, "ip_hdr has padding");
_Static_assert(sizeof(struct udp_hdr) == 8, "udp_hdr has padding");

enum drop_reason {
    ACCEPT = 0,
    DROP_SHORT,
    DROP_VERSION,
    DROP_CHECKSUM,
    DROP_FRAGMENT,
    DROP_PROTO,
    DROP_NOT_OURS,
    DROP_NO_PORT,
    DROP_MAX
};

static unsigned long stats[DROP_MAX];

#define IPADDR(a, b, c, d) \
    ((uint32_t)(a) << 24 | (uint32_t)(b) << 16 | (uint32_t)(c) << 8 | (uint32_t)(d))

/* Host byte order is found out at run time, the compiler folds it anyway. */
static uint16_t htons(uint16_t v)
{
    const union { uint16_t u; uint8_t b[2]; } probe = { 1 };
    return probe.b[0] ? (uint16_t)(v << 8 | v >> 8) : v;
}

static uint32_t htonl(uint32_t v)
{
    const union { uint16_t u; uint8_t b[2]; } probe = { 1 };
    if (!probe.b[0])
        return v;
    return v << 24 | (v & 0xff00) << 8 | (v >> 8 & 0xff00) | v >> 24;
}

#define ntohs htons
#define ntohl htonl

static void copy(void *dst, const void *src, size_t n)
{
    uint8_t *d = dst;
    const uint8_t *s = src;
    while (n--)
        *d++ = *s++;
}

/* RFC 1071, works on bytes so that alignment does not matter */
static uint32_t csum_add(uint32_t sum, const void *data, size_t len)
{
    const uint8_t *p = data;

    for (; len > 1; len -= 2, p += 2)
        sum += (uint32_t)p[0] << 8 | p[1];
    if (len)
        sum += (uint32_t)p[0] << 8;
    return sum;
}

static uint16_t csum_fold(uint32_t sum)
{
    while (sum >> 16)
        sum = (sum & 0xffff) + (sum >> 16);
    return (uint16_t)~sum;
}

static uint16_t udp_csum(uint32_t src, uint32_t dst, const uint8_t *seg, size_t len)
{
    struct { uint32_t src, dst; uint8_t zero, proto; uint16_t len; } ph;

    ph.src = src;
    ph.dst = dst;
    ph.zero = 0;
    ph.proto = IPPROTO_UDP;
    ph.len = htons((uint16_t)len);
    return csum_fold(csum_add(csum_add(0, &ph, sizeof ph), seg, len));
}

/* addresses in network order, ports in host order; returns the total length */
static size_t udp_output(uint8_t *pkt, uint32_t src, uint16_t sport,
                         uint32_t dst, uint16_t dport,
                         const void *data, size_t len)
{
    static uint16_t ip_id = 0x1234;
    struct ip_hdr ip = {0};
    struct udp_hdr udp = {0};
    const size_t total = sizeof ip + sizeof udp + len;
    uint8_t *seg = pkt + sizeof ip;

    if (total > MTU)
        return 0;

    udp.sport = htons(sport);
    udp.dport = htons(dport);
    udp.len = htons((uint16_t)(sizeof udp + len));
    copy(seg, &udp, sizeof udp);
    copy(seg + sizeof udp, data, len);
    udp.sum = htons(udp_csum(src, dst, seg, sizeof udp + len));
    if (udp.sum == 0)
        udp.sum = 0xffff;
    copy(seg, &udp, sizeof udp);

    ip.ver_ihl = IP_VERSION << 4 | sizeof ip / 4;
    ip.len = htons((uint16_t)total);
    ip.id = htons(ip_id++);
    ip.off = htons(IP_DF);
    ip.ttl = 64;
    ip.proto = IPPROTO_UDP;
    ip.src = src;
    ip.dst = dst;
    ip.sum = htons(csum_fold(csum_add(0, &ip, sizeof ip)));
    copy(pkt, &ip, sizeof ip);
    return total;
}

static const uint32_t my_addr = IPADDR(10, 0, 0, 2);

/* handle one packet; an accepted one is answered into reply */
static enum drop_reason ip_input(const uint8_t *pkt, size_t len,
                                 uint8_t *reply, size_t *reply_len)
{
    struct ip_hdr ip;
    struct udp_hdr udp;
    size_t hlen, total, ulen;
    uint8_t text[MTU];

    *reply_len = 0;
    if (len < sizeof ip)
        return DROP_SHORT;
    copy(&ip, pkt, sizeof ip);
    hlen = (size_t)(ip.ver_ihl & 0x0f) * 4;
    total = ntohs(ip.len);
    if (ip.ver_ihl >> 4 != IP_VERSION)
        return DROP_VERSION;
    if (hlen < sizeof ip || total > len || hlen + sizeof udp > total)
        return DROP_SHORT;
    if (csum_fold(csum_add(0, pkt, hlen)) != 0)
        return DROP_CHECKSUM;
    if (ntohs(ip.off) & ~(unsigned)IP_DF)       /* offset or more fragments */
        return DROP_FRAGMENT;
    if (ip.proto != IPPROTO_UDP)
        return DROP_PROTO;
    if (ntohl(ip.dst) != my_addr)
        return DROP_NOT_OURS;

    copy(&udp, pkt + hlen, sizeof udp);
    ulen = ntohs(udp.len);
    if (ulen < sizeof udp || ulen > total - hlen)
        return DROP_SHORT;
    if (udp.sum != 0 && udp_csum(ip.src, ip.dst, pkt + hlen, ulen) != 0)
        return DROP_CHECKSUM;
    if (ntohs(udp.dport) != 7)
        return DROP_NO_PORT;

    ulen -= sizeof udp;
    copy(text, pkt + hlen + sizeof udp, ulen);
    *reply_len = udp_output(reply, ip.dst, 7, ip.src, ntohs(udp.sport), text, ulen);
    return ACCEPT;
}

/* change a byte of the header and repair the checksum */
static void patch(uint8_t *pkt, size_t off, uint8_t val)
{
    uint16_t sum;

    pkt[off] = val;
    pkt[10] = pkt[11] = 0;
    sum = csum_fold(csum_add(0, pkt, 20));
    pkt[10] = (uint8_t)(sum >> 8);
    pkt[11] = (uint8_t)sum;
}

int main(void)
{
    static const char msg[] = "The quick brown fox jumps over the lazy dog";
    const uint32_t peer = htonl(IPADDR(10, 0, 0, 1)), me = htonl(my_addr);
    uint8_t pkt[MTU], work[MTU], out[MTU];
    size_t len, rlen = 0;
    uint32_t digest = 0;

    for (int i = 0; i < 10; i++) {
        len = udp_output(pkt, peer, (uint16_t)(40000 + i), me, i == 9 ? 9 : 7,
                         msg, sizeof msg - 1 - (size_t)i);
        copy(work, pkt, len);
        switch (i) {
        case 1: len = 19; break;
        case 2: patch(work, 0, 0x65); break;
        case 3: work[8]--; break;                   /* ttl without checksum */
        case 4: patch(work, 6, 0x20); break;        /* more fragments */
        case 5: patch(work, 9, 6); break;           /* TCP */
        case 6: patch(work, 19, 3); break;          /* other host */
        case 7: work[len - 1] ^= 1; break;
        case 8: len -= 4; break;
        }
        stats[ip_input(work, len, out, &rlen)]++;
        for (size_t k = 0; k < rlen; k++)
            digest = digest * 257 + out[k];
    }

    /* the reply to our own reply goes nowhere: wrong address */
    len = udp_output(pkt, peer, 40000, me, 7, msg, 5);
    if (ip_input(pkt, len, out, &rlen) != ACCEPT)
        return 1;
    stats[ip_input(out, rlen, work, &len)]++;

    for (int i = 0; i < DROP_MAX; i++)
        digest = digest * 11 + (uint32_t)stats[i];
    return (int)((digest ^ digest >> 16 ^ digest >> 8) & 0xff);
}
