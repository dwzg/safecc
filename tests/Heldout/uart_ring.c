/*
 * UART driver with receive and transmit ring buffers, run against a simulated
 * peripheral.  The "hardware" loops transmitted bytes back to the receiver
 * with a transformation; the interrupt handler moves data between the data
 * register and the rings.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define SR_RXNE   (1u << 0)
#define SR_TXE    (1u << 1)
#define SR_ORE    (1u << 2)
#define CR_RXIE   (1u << 0)
#define CR_TXIE   (1u << 1)
#define CR_EN     (1u << 7)

typedef struct {
    volatile uint32_t SR;
    volatile uint32_t DR_IN;
    volatile uint32_t DR_OUT;
    volatile uint32_t CR;
} uart_regs_t;

static uart_regs_t uart0_hw;
#define UART0 (&uart0_hw)

#define RING_SIZE 16u           /* power of two */
#define RING_MASK (RING_SIZE - 1u)

typedef struct {
    volatile uint8_t head;      /* written by producer only */
    volatile uint8_t tail;      /* written by consumer only */
    uint8_t data[RING_SIZE];
} ring_t;

static ring_t rx_ring, tx_ring;
static volatile uint16_t rx_dropped;
static volatile uint16_t overruns;

static inline uint8_t ring_count(const ring_t *r)
{
    return (uint8_t)(r->head - r->tail);
}

static bool ring_put(ring_t *r, uint8_t b)
{
    uint8_t h = r->head;
    if ((uint8_t)(h - r->tail) == RING_SIZE)
        return false;
    r->data[h & RING_MASK] = b;
    r->head = (uint8_t)(h + 1u);
    return true;
}

static bool ring_get(ring_t *r, uint8_t *b)
{
    uint8_t t = r->tail;
    if (t == r->head)
        return false;
    *b = r->data[t & RING_MASK];
    r->tail = (uint8_t)(t + 1u);
    return true;
}

static void uart_isr(void)
{
    uint32_t sr = UART0->SR;

    if (sr & SR_ORE) {
        overruns++;
        UART0->SR &= ~SR_ORE;
    }
    if ((sr & SR_RXNE) && (UART0->CR & CR_RXIE)) {
        uint8_t b = (uint8_t)UART0->DR_IN;
        UART0->SR &= ~SR_RXNE;
        if (!ring_put(&rx_ring, b))
            rx_dropped++;
    }
    if ((sr & SR_TXE) && (UART0->CR & CR_TXIE)) {
        uint8_t b;
        if (ring_get(&tx_ring, &b)) {
            UART0->DR_OUT = b;
            UART0->SR &= ~SR_TXE;
        } else {
            UART0->CR &= ~CR_TXIE;      /* nothing left to send */
        }
    }
}

/* One byte time on the wire: whatever was sent comes back, case swapped. */
static void hw_step(void)
{
    if (!(UART0->SR & SR_TXE)) {
        uint8_t b = (uint8_t)UART0->DR_OUT;
        if ((b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z'))
            b ^= 0x20;
        if (UART0->SR & SR_RXNE)
            UART0->SR |= SR_ORE;
        UART0->DR_IN = b;
        UART0->SR |= SR_RXNE | SR_TXE;
    }
    uart_isr();
}

static void uart_init(void)
{
    UART0->SR = SR_TXE;
    UART0->CR = CR_EN | CR_RXIE;
}

static size_t uart_write(const char *s, size_t n)
{
    size_t i;
    for (i = 0; i < n; i++)
        if (!ring_put(&tx_ring, (uint8_t)s[i]))
            break;
    if (i)
        UART0->CR |= CR_TXIE;
    return i;
}

static size_t uart_read(uint8_t *buf, size_t n)
{
    size_t i = 0;
    while (i < n && ring_get(&rx_ring, &buf[i]))
        i++;
    return i;
}

int main(void)
{
    static const char msg[] = "Hello from the ring-buffered UART driver, 73!";
    const size_t len = sizeof msg - 1;
    uint8_t got[64];
    size_t sent = 0, received = 0;
    unsigned ticks = 0;

    uart_init();
    while (received < len) {
        sent += uart_write(msg + sent, len - sent);
        hw_step();
        if (++ticks % 5 == 0)
            received += uart_read(got + received, sizeof got - received);
        if (ticks > 1000)
            return 1;
    }
    if (received != len || rx_dropped || overruns)
        return 2;

    uint8_t sum = 0;
    for (size_t i = 0; i < len; i++) {
        uint8_t want = (uint8_t)msg[i];
        if ((want | 0x20) >= 'a' && (want | 0x20) <= 'z')
            want ^= 0x20;
        if (got[i] != want)
            return 3;
        sum = (uint8_t)(sum * 3 + got[i]);
    }

    /* Now never read, so the receive ring fills and further bytes are lost. */
    for (int round = 0; round < 3; round++) {
        uart_write("0123456789", 10);
        for (int i = 0; i < 12; i++)
            hw_step();
    }
    if (ring_count(&rx_ring) != RING_SIZE || rx_dropped != 30 - RING_SIZE)
        return 4;

    return (sum + rx_dropped + (int)ticks) % 100 + 20;
}
