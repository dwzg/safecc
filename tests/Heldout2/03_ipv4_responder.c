/*
 * A one-interface IPv4 responder in the style of small boot-ROM stacks:
 * answers ARP requests, ICMP echo, and a UDP "time"/"echo" service.
 */
#include <stddef.h>
#include <stdint.h>

typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;

#define ETH_ALEN	6
#define ETH_HLEN	14
#define ETH_P_IP	0x0800
#define ETH_P_ARP	0x0806
#define IPPROTO_ICMP	1
#define IPPROTO_UDP	17
#define IP(a,b,c,d)	(((u32)(a) << 24) | ((u32)(b) << 16) | ((u32)(c) << 8) | (u32)(d))

struct netif {
	u8 mac[ETH_ALEN];
	u32 ip;
	u32 netmask;
	u16 ip_id;
	u32 rx, tx, drop_csum, drop_proto, drop_len;
	u8 txbuf[1514];
	size_t txlen;
};

struct arp_entry { u32 ip; u8 mac[ETH_ALEN]; u8 age; };
static struct arp_entry arp_cache[4];

static u16 get16(const u8 *p) { return (u16)((p[0] << 8) | p[1]); }
static u32 get32(const u8 *p) { return ((u32)get16(p) << 16) | get16(p + 2); }
static void put16(u8 *p, u16 v) { p[0] = (u8)(v >> 8); p[1] = (u8)v; }
static void put32(u8 *p, u32 v) { put16(p, (u16)(v >> 16)); put16(p + 2, (u16)v); }

static void copy(u8 *d, const u8 *s, size_t n) { while (n--) *d++ = *s++; }

static int same(const u8 *a, const u8 *b, size_t n)
{
	while (n--)
		if (*a++ != *b++)
			return 0;
	return 1;
}

/* one's complement sum, not folded */
static u32 csum_partial(const u8 *p, size_t n, u32 sum)
{
	while (n > 1) {
		sum += get16(p);
		p += 2;
		n -= 2;
	}
	if (n)
		sum += (u32)p[0] << 8;
	return sum;
}

static u16 csum_fold(u32 sum)
{
	while (sum >> 16)
		sum = (sum & 0xffff) + (sum >> 16);
	return (u16)~sum;
}

static void arp_learn(u32 ip, const u8 *mac)
{
	struct arp_entry *victim = &arp_cache[0], *e;

	for (e = arp_cache; e < arp_cache + 4; e++) {
		if (e->age < 255)
			e->age++;
		if (e->ip == ip) {
			victim = e;
			break;
		}
		if (e->age > victim->age)
			victim = e;
	}
	victim->ip = ip;
	victim->age = 0;
	copy(victim->mac, mac, ETH_ALEN);
}

static u8 *eth_begin(struct netif *nif, const u8 *dst, u16 proto)
{
	copy(nif->txbuf, dst, ETH_ALEN);
	copy(nif->txbuf + 6, nif->mac, ETH_ALEN);
	put16(nif->txbuf + 12, proto);
	return nif->txbuf + ETH_HLEN;
}

static void eth_xmit(struct netif *nif, size_t payload)
{
	if (payload < 46) {		/* pad to the minimum frame */
		u8 *p = nif->txbuf + ETH_HLEN;
		size_t i;
		for (i = payload; i < 46; i++)
			p[i] = 0;
		payload = 46;
	}
	nif->txlen = ETH_HLEN + payload;
	nif->tx++;
}

static void arp_input(struct netif *nif, const u8 *p, size_t len)
{
	u8 *r;

	if (len < 28) {
		nif->drop_len++;
		return;
	}
	if (get16(p) != 1 || get16(p + 2) != ETH_P_IP || p[4] != 6 || p[5] != 4)
		return;
	arp_learn(get32(p + 14), p + 8);
	if (get16(p + 6) != 1 || get32(p + 24) != nif->ip)
		return;
	r = eth_begin(nif, p + 8, ETH_P_ARP);
	copy(r, p, 6);
	put16(r + 6, 2);
	copy(r + 8, nif->mac, ETH_ALEN);
	put32(r + 14, nif->ip);
	copy(r + 18, p + 8, 10);
	eth_xmit(nif, 28);
}

/* The payload must already be in place, 20 bytes after the returned base. */
static void ip_output(struct netif *nif, const u8 *eth_dst, u32 daddr,
		      u8 proto, size_t payload)
{
	u8 *ip = eth_begin(nif, eth_dst, ETH_P_IP);

	ip[0] = 0x45;
	ip[1] = 0;
	put16(ip + 2, (u16)(20 + payload));
	put16(ip + 4, nif->ip_id++);
	put16(ip + 6, 0x4000);
	ip[8] = 64;
	ip[9] = proto;
	put16(ip + 10, 0);
	put32(ip + 12, nif->ip);
	put32(ip + 16, daddr);
	put16(ip + 10, csum_fold(csum_partial(ip, 20, 0)));
	eth_xmit(nif, 20 + payload);
}

static u32 pseudo(u32 s, u32 d, u8 proto, size_t len)
{
	return (s >> 16) + (s & 0xffff) + (d >> 16) + (d & 0xffff) + proto + (u32)len;
}

static void udp_input(struct netif *nif, const u8 *eth, u32 saddr,
		      const u8 *uh, size_t len)
{
	u8 *r = nif->txbuf + ETH_HLEN + 20;
	size_t ulen, dlen, i;
	u16 c;

	if (len < 8 || (ulen = get16(uh + 4)) < 8 || ulen > len) {
		nif->drop_len++;
		return;
	}
	if (get16(uh + 6) != 0 &&
	    csum_fold(csum_partial(uh, ulen, pseudo(saddr, nif->ip, IPPROTO_UDP, ulen))) != 0) {
		nif->drop_csum++;
		return;
	}
	switch (get16(uh + 2)) {
	case 7:					/* echo, upper-cased */
		dlen = ulen - 8;
		for (i = 0; i < dlen; i++) {
			u8 ch = uh[8 + i];
			r[8 + i] = (ch >= 'a' && ch <= 'z') ? (u8)(ch - 'a' + 'A') : ch;
		}
		break;
	case 37:				/* time */
		dlen = 4;
		put32(r + 8, 3913056000u + nif->rx);
		break;
	default:
		nif->drop_proto++;
		return;
	}
	copy(r, uh + 2, 2);
	copy(r + 2, uh, 2);
	put16(r + 4, (u16)(dlen + 8));
	put16(r + 6, 0);
	c = csum_fold(csum_partial(r, dlen + 8, pseudo(nif->ip, saddr, IPPROTO_UDP, dlen + 8)));
	put16(r + 6, c ? c : 0xffff);
	ip_output(nif, eth + 6, saddr, IPPROTO_UDP, dlen + 8);
}

static void icmp_input(struct netif *nif, const u8 *eth, u32 saddr,
		       const u8 *p, size_t len)
{
	u8 *r = nif->txbuf + ETH_HLEN + 20;

	if (len < 8) {
		nif->drop_len++;
		return;
	}
	if (csum_fold(csum_partial(p, len, 0)) != 0) {
		nif->drop_csum++;
		return;
	}
	if (p[0] != 8 || p[1] != 0) {
		nif->drop_proto++;
		return;
	}
	copy(r, p, len);
	r[0] = 0;
	put16(r + 2, 0);
	put16(r + 2, csum_fold(csum_partial(r, len, 0)));
	ip_output(nif, eth + 6, saddr, IPPROTO_ICMP, len);
}

static void netif_input(struct netif *nif, const u8 *f, size_t len)
{
	static const u8 bcast[ETH_ALEN] = { 0xff, 0xff, 0xff, 0xff, 0xff, 0xff };
	const u8 *ip = f + ETH_HLEN;
	size_t hl, tl;

	nif->txlen = 0;
	nif->rx++;
	if (len < ETH_HLEN + 20) {
		nif->drop_len++;
		return;
	}
	if (!same(f, nif->mac, ETH_ALEN) && !same(f, bcast, ETH_ALEN))
		return;
	if (get16(f + 12) == ETH_P_ARP) {
		arp_input(nif, ip, len - ETH_HLEN);
		return;
	}
	if (get16(f + 12) != ETH_P_IP || (ip[0] >> 4) != 4) {
		nif->drop_proto++;
		return;
	}
	hl = (size_t)(ip[0] & 15) * 4;
	tl = get16(ip + 2);
	if (hl < 20 || tl < hl || tl > len - ETH_HLEN) {
		nif->drop_len++;
		return;
	}
	if (csum_fold(csum_partial(ip, hl, 0)) != 0) {
		nif->drop_csum++;
		return;
	}
	if (get32(ip + 16) != nif->ip || (get16(ip + 6) & 0x3fff) != 0)
		return;
	if (((get32(ip + 12) ^ nif->ip) & nif->netmask) == 0)
		arp_learn(get32(ip + 12), f + 6);
	if (ip[9] == IPPROTO_ICMP)
		icmp_input(nif, f, get32(ip + 12), ip + hl, tl - hl);
	else if (ip[9] == IPPROTO_UDP)
		udp_input(nif, f, get32(ip + 12), ip + hl, tl - hl);
	else
		nif->drop_proto++;
}

/* ---- the other side of the cable: a client using the same routines ---- */

static struct netif server = {
	.mac = { 0x02, 0, 0, 0, 0, 1 }, .ip = IP(10, 0, 0, 1), .netmask = 0xffffff00,
	.ip_id = 1000
};
static struct netif client = {
	.mac = { 0x02, 0, 0, 0, 0, 9 }, .ip = IP(10, 0, 0, 9), .netmask = 0xffffff00,
	.ip_id = 7
};

static u32 digest = 5381;

static void exchange(void)
{
	size_t i;

	netif_input(&server, client.txbuf, client.txlen);
	digest = digest * 33 + (u32)server.txlen;
	for (i = 0; i < server.txlen; i++)
		digest = digest * 33 + server.txbuf[i];
}

static void send_udp(u16 port, const char *text, int corrupt)
{
	u8 *u = client.txbuf + ETH_HLEN + 20;
	size_t n = 0;

	while (text[n]) {
		u[8 + n] = (u8)text[n];
		n++;
	}
	put16(u, 5353);
	put16(u + 2, port);
	put16(u + 4, (u16)(n + 8));
	put16(u + 6, 0);
	put16(u + 6, csum_fold(csum_partial(u, n + 8, pseudo(client.ip, server.ip, IPPROTO_UDP, n + 8))));
	u[8] ^= (u8)corrupt;
	ip_output(&client, server.mac, server.ip, IPPROTO_UDP, n + 8);
	exchange();
}

int main(void)
{
	static const u8 ones[ETH_ALEN] = { 255, 255, 255, 255, 255, 255 };
	u8 *p;
	int i;

	p = eth_begin(&client, ones, ETH_P_ARP);
	put16(p, 1);
	put16(p + 2, ETH_P_IP);
	p[4] = 6;
	p[5] = 4;
	put16(p + 6, 1);
	copy(p + 8, client.mac, 6);
	put32(p + 14, client.ip);
	for (i = 18; i < 24; i++)
		p[i] = 0;
	put32(p + 24, server.ip);
	eth_xmit(&client, 28);
	exchange();
	if (server.txlen != 60 || get16(server.txbuf + ETH_HLEN + 6) != 2)
		return 241;

	for (i = 0; i < 3; i++) {
		p = client.txbuf + ETH_HLEN + 20;
		p[0] = 8;
		p[1] = 0;
		put16(p + 2, 0);
		put16(p + 4, 0xbeef);
		put16(p + 6, (u16)i);
		copy(p + 8, (const u8 *)"abcdefghijklmnopqrstuvwabcdefghi", 32);
		put16(p + 2, csum_fold(csum_partial(p, 39, 0)));
		ip_output(&client, server.mac, server.ip, IPPROTO_ICMP, 39);
		exchange();
		if (server.txlen != ETH_HLEN + 20 + 39)
			return 242;
	}
	send_udp(7, "The quick brown fox jumps over 13 lazy dogs", 0);
	send_udp(37, "?", 0);
	send_udp(7, "damaged", 0x10);
	send_udp(9999, "nobody home", 0);
	client.txbuf[ETH_HLEN + 8] ^= 1;	/* break the header checksum */
	exchange();
	client.txlen = 20;
	exchange();

	/* the replies must be acceptable to the client's own input path */
	send_udp(7, "x", 0);
	netif_input(&client, server.txbuf, server.txlen);
	if (client.drop_csum || client.drop_len || server.drop_csum != 2
	    || server.drop_proto != 1 || server.drop_len != 1)
		return 243;

	digest = digest * 33 + server.tx;
	digest = digest * 33 + arp_cache[0].mac[5];
	return (int)(1 + digest % 239);
}
