/*
 * uart.c - interrupt-driven UART driver
 *
 * The register block is that of a 16550-like device with separate FIFOs.
 * On the bench it is backed by a small device model (see "bench" below), so
 * that the driver itself is the code that would run on the target.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct {
	volatile uint32_t DR;		/* data */
	volatile uint32_t SR;		/* status */
	volatile uint32_t CR;		/* control */
	volatile uint32_t BRR;		/* baud rate divisor */
	volatile uint32_t ICR;		/* interrupt clear, write one to clear */
} uart_regs_t;

#define UART_SR_RXNE	(1u << 0)
#define UART_SR_TXE	(1u << 1)
#define UART_SR_ORE	(1u << 2)
#define UART_SR_FE	(1u << 3)

#define UART_CR_EN	(1u << 0)
#define UART_CR_RXIE	(1u << 1)
#define UART_CR_TXIE	(1u << 2)
#define UART_CR_PARITY_Pos	4
#define UART_CR_PARITY_Msk	(3u << UART_CR_PARITY_Pos)

#define RING_SIZE	64u		/* power of two */
#define RING_MASK	(RING_SIZE - 1u)

struct ring {
	volatile uint16_t head;		/* written by producer */
	volatile uint16_t tail;		/* written by consumer */
	uint8_t buf[RING_SIZE];
};

enum uart_parity { UART_PARITY_NONE, UART_PARITY_EVEN, UART_PARITY_ODD };

struct uart_config {
	uint32_t clock_hz;
	uint32_t baud;
	enum uart_parity parity;
};

struct uart {
	uart_regs_t *regs;
	struct ring rx;
	struct ring tx;
	struct {
		uint32_t rx_bytes;
		uint32_t tx_bytes;
		uint16_t overruns;
		uint16_t framing;
		uint16_t dropped;
	} stats;
};

/* ---- ring buffer ------------------------------------------------------- */

static inline unsigned ring_count(const struct ring *r)
{
	return (unsigned)(uint16_t)(r->head - r->tail);
}

static bool ring_put(struct ring *r, uint8_t c)
{
	uint16_t head = r->head;

	if (ring_count(r) == RING_SIZE)
		return false;
	r->buf[head & RING_MASK] = c;
	r->head = (uint16_t)(head + 1);
	return true;
}

static int ring_get(struct ring *r)
{
	uint16_t tail = r->tail;
	int c;

	if (ring_count(r) == 0)
		return -1;
	c = r->buf[tail & RING_MASK];
	r->tail = (uint16_t)(tail + 1);
	return c;
}

/* ---- driver ------------------------------------------------------------ */

static int uart_init(struct uart *u, uart_regs_t *regs,
		     const struct uart_config *cfg)
{
	uint32_t div;

	if (cfg->baud == 0)
		return -1;
	/* divisor in 1/16 units, rounded to nearest */
	div = (cfg->clock_hz + cfg->baud / 2u) / cfg->baud;
	if (div < 16u || div > 0xFFFFu)
		return -1;

	u->regs = regs;
	u->rx.head = u->rx.tail = 0;
	u->tx.head = u->tx.tail = 0;
	u->stats.rx_bytes = u->stats.tx_bytes = 0;
	u->stats.overruns = u->stats.framing = u->stats.dropped = 0;

	regs->CR = 0;
	regs->BRR = div;
	regs->CR = (regs->CR & ~UART_CR_PARITY_Msk)
		 | ((uint32_t)cfg->parity << UART_CR_PARITY_Pos);
	regs->CR |= UART_CR_EN | UART_CR_RXIE;
	return 0;
}

static void uart_irq_handler(struct uart *u)
{
	uart_regs_t *r = u->regs;
	uint32_t sr = r->SR;

	if (sr & UART_SR_ORE) {
		u->stats.overruns++;
		r->ICR = UART_SR_ORE;
	}
	if (sr & UART_SR_RXNE) {
		uint8_t c = (uint8_t)(r->DR & 0xFFu);

		if (sr & UART_SR_FE) {
			u->stats.framing++;
			r->ICR = UART_SR_FE;
		} else if (ring_put(&u->rx, c)) {
			u->stats.rx_bytes++;
		} else {
			u->stats.dropped++;
		}
		r->ICR = UART_SR_RXNE;	/* stands for the read of DR */
	}
	if ((sr & UART_SR_TXE) && (r->CR & UART_CR_TXIE)) {
		int c = ring_get(&u->tx);

		if (c < 0) {
			r->CR &= ~UART_CR_TXIE;
		} else {
			r->DR = (uint32_t)c;
			r->SR &= ~UART_SR_TXE;
			u->stats.tx_bytes++;
		}
	}
}

static size_t uart_write(struct uart *u, const void *data, size_t len)
{
	const uint8_t *p = data;
	size_t n = 0;

	while (n < len && ring_put(&u->tx, p[n]))
		n++;
	if (n > 0)
		u->regs->CR |= UART_CR_TXIE;
	return n;
}

static size_t uart_read(struct uart *u, void *data, size_t len)
{
	uint8_t *p = data;
	size_t n = 0;
	int c;

	while (n < len && (c = ring_get(&u->rx)) >= 0)
		p[n++] = (uint8_t)c;
	return n;
}

/* ---- bench: device model ----------------------------------------------- */

static uart_regs_t uart1_regs;

struct bench {
	uint8_t wire[512];	/* what the transmitter put on the line */
	size_t wire_len;
	uint32_t ticks;
};

static void model_clear_flags(uart_regs_t *r)
{
	r->SR &= ~(r->ICR & (UART_SR_RXNE | UART_SR_ORE | UART_SR_FE));
	r->ICR = 0;
}

/* One character time: finish a transmission, optionally receive one byte. */
static void model_step(struct bench *b, struct uart *u, int rx, bool bad_stop)
{
	uart_regs_t *r = u->regs;

	b->ticks += r->BRR;
	if (!(r->SR & UART_SR_TXE)) {
		if (b->wire_len < sizeof b->wire)
			b->wire[b->wire_len++] = (uint8_t)r->DR;
		r->SR |= UART_SR_TXE;
	}
	if (rx >= 0) {
		if (r->SR & UART_SR_RXNE)
			r->SR |= UART_SR_ORE;
		else
			r->DR = (uint32_t)rx;
		r->SR |= UART_SR_RXNE | (bad_stop ? UART_SR_FE : 0u);
	}
	if (r->SR & (UART_SR_RXNE | UART_SR_TXE))
		uart_irq_handler(u);
	model_clear_flags(r);
}

static uint32_t fnv1a(uint32_t h, const uint8_t *p, size_t n)
{
	while (n--) {
		h ^= *p++;
		h *= 16777619u;
	}
	return h;
}

int main(void)
{
	static struct uart uart1;
	static struct bench bench;
	static const char banner[] = "bootloader v2.1 ready\r\n> ";
	const struct uart_config cfg = {
		.clock_hz = 48000000u,
		.baud = 115200u,
		.parity = UART_PARITY_EVEN,
	};
	const struct uart_config bad = { .clock_hz = 1000000u, .baud = 921600u };
	uint32_t h = 2166136261u;
	uint8_t big[100], in[80];
	size_t n, sent;
	unsigned i;

	if (uart_init(&uart1, &uart1_regs, &bad) == 0)
		return 248;
	uart1_regs.SR = UART_SR_TXE;
	if (uart_init(&uart1, &uart1_regs, &cfg) != 0)
		return 249;
	h = (h ^ uart1_regs.BRR) * 16777619u;
	h = (h ^ uart1_regs.CR) * 16777619u;

	/* plain transmission */
	sent = uart_write(&uart1, banner, sizeof banner - 1);
	for (i = 0; i < 40; i++)
		model_step(&bench, &uart1, -1, false);
	h = fnv1a(h, bench.wire, bench.wire_len);
	if (bench.wire_len != sent || (uart1_regs.CR & UART_CR_TXIE))
		return 250;

	/* full duplex; the application drains slowly, with one framing error */
	for (i = 0; i < sizeof big; i++)
		big[i] = (uint8_t)(i * 37u + 11u);
	sent = 0;
	for (i = 0; i < 160; i++) {
		if (sent < sizeof big)
			sent += uart_write(&uart1, big + sent, sizeof big - sent);
		model_step(&bench, &uart1, (int)((i * i + 5u) & 0xFFu), i == 77);
		if (i % 8u == 7u) {
			n = uart_read(&uart1, in, 5);
			h = fnv1a(h, in, n);
		}
	}
	/* drain */
	while ((n = uart_read(&uart1, in, sizeof in)) > 0)
		h = fnv1a(h, in, n);
	h = fnv1a(h, bench.wire, bench.wire_len);

	h = (h ^ uart1.stats.rx_bytes) * 16777619u;
	h = (h ^ uart1.stats.tx_bytes) * 16777619u;
	h = (h ^ uart1.stats.overruns) * 16777619u;
	h = (h ^ uart1.stats.framing) * 16777619u;
	h = (h ^ uart1.stats.dropped) * 16777619u;
	h = (h ^ bench.ticks) * 16777619u;

	return (int)((h ^ (h >> 16)) % 240u) + 1;
}
