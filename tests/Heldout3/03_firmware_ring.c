/*******************************************************************************
 * File    : uart_drv.c
 * Brief   : Interrupt driven UART driver, simulated peripheral for bench tests
 *******************************************************************************/
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

/* ---- Register map -------------------------------------------------------- */
typedef struct
{
    volatile uint32_t RDR;      /* 0x00 received data       */
    volatile uint32_t TDR;      /* 0x04 data to send        */
    volatile uint32_t SR;       /* 0x08 status              */
    volatile uint32_t CR;       /* 0x0C control             */
    volatile uint32_t BRR;      /* 0x10 baud rate           */
} UART_TypeDef;

#define UART_SR_RXNE        (1UL << 0)
#define UART_SR_TXE         (1UL << 1)
#define UART_SR_ORE         (1UL << 3)

#define UART_CR_EN          (1UL << 0)
#define UART_CR_RXIE        (1UL << 1)
#define UART_CR_TXIE        (1UL << 2)

#define SET_BIT(REG, BIT)   ((REG) |= (BIT))
#define CLEAR_BIT(REG, BIT) ((REG) &= ~(BIT))
#define READ_BIT(REG, BIT)  ((REG) & (BIT))

static UART_TypeDef uart1_regs;     /* on target: (UART_TypeDef *)0x40013800 */
#define UART1               (&uart1_regs)

#define F_CPU               72000000UL
#define BAUDRATE            115200UL

/* ---- Ring buffers -------------------------------------------------------- */
#define RB_SIZE             32U             /* power of two */
#define RB_MASK             (RB_SIZE - 1U)

typedef struct
{
    uint8_t           buf[RB_SIZE];
    volatile uint16_t head;
    volatile uint16_t tail;
} ringbuf_t;

static ringbuf_t rx_rb;
static ringbuf_t tx_rb;
static volatile uint32_t rx_overruns;

static bool rb_put(ringbuf_t *rb, uint8_t b)
{
    uint16_t next = (uint16_t)((rb->head + 1U) & RB_MASK);
    if (next == rb->tail)
    {
        return false;
    }
    rb->buf[rb->head] = b;
    rb->head = next;
    return true;
}

static bool rb_get(ringbuf_t *rb, uint8_t *b)
{
    if (rb->head == rb->tail)
    {
        return false;
    }
    *b = rb->buf[rb->tail];
    rb->tail = (uint16_t)((rb->tail + 1U) & RB_MASK);
    return true;
}

/* ---- Driver -------------------------------------------------------------- */
void UART1_IRQHandler(void)
{
    uint32_t sr = UART1->SR;

    if ((sr & UART_SR_RXNE) && READ_BIT(UART1->CR, UART_CR_RXIE))
    {
        uint8_t d = (uint8_t)UART1->RDR;
        CLEAR_BIT(UART1->SR, UART_SR_RXNE);
        if (!rb_put(&rx_rb, d))
        {
            rx_overruns++;
        }
    }

    if ((sr & UART_SR_TXE) && READ_BIT(UART1->CR, UART_CR_TXIE))
    {
        uint8_t d;
        if (rb_get(&tx_rb, &d))
        {
            UART1->TDR = d;
            CLEAR_BIT(UART1->SR, UART_SR_TXE);
        }
        else
        {
            CLEAR_BIT(UART1->CR, UART_CR_TXIE);
        }
    }
}

static void uart_init(uint32_t baud)
{
    UART1->CR  = 0;
    UART1->BRR = (F_CPU + baud / 2U) / baud;
    UART1->SR  = UART_SR_TXE;
    SET_BIT(UART1->CR, UART_CR_EN | UART_CR_RXIE);
}

static void uart_write(const uint8_t *data, size_t len)
{
    for (size_t i = 0; i < len; i++)
    {
        while (!rb_put(&tx_rb, data[i]))
        {
            UART1_IRQHandler();             /* bench: no real interrupts */
        }
    }
    SET_BIT(UART1->CR, UART_CR_TXIE);
}

/* ---- Frame receiver: 0xA5 len payload... checksum ------------------------ */
typedef enum
{
    ST_SYNC,
    ST_LEN,
    ST_DATA,
    ST_CSUM
} rx_state_t;

static struct
{
    rx_state_t state;
    uint8_t    len;
    uint8_t    idx;
    uint8_t    sum;
    uint8_t    data[16];
    uint16_t   good;
    uint16_t   bad;
    uint32_t   payload_sum;
} frame;

static void frame_task(void)
{
    uint8_t c;

    while (rb_get(&rx_rb, &c))
    {
        switch (frame.state)
        {
        case ST_SYNC:
            if (c == 0xA5U)
            {
                frame.state = ST_LEN;
            }
            break;
        case ST_LEN:
            if (c == 0U || c > sizeof(frame.data))
            {
                frame.bad++;
                frame.state = ST_SYNC;
                break;
            }
            frame.len = c;
            frame.idx = 0;
            frame.sum = c;
            frame.state = ST_DATA;
            break;
        case ST_DATA:
            frame.data[frame.idx++] = c;
            frame.sum = (uint8_t)(frame.sum + c);
            if (frame.idx == frame.len)
            {
                frame.state = ST_CSUM;
            }
            break;
        case ST_CSUM:
            if (c == (uint8_t)(~frame.sum))
            {
                static const uint8_t ack[] = { 'O', 'K', '\r', '\n' };
                frame.good++;
                for (uint8_t i = 0; i < frame.len; i++)
                {
                    frame.payload_sum += frame.data[i];
                }
                uart_write(ack, sizeof(ack));
            }
            else
            {
                frame.bad++;
            }
            frame.state = ST_SYNC;
            break;
        default:
            frame.state = ST_SYNC;
            break;
        }
    }
}

/* ---- Bench --------------------------------------------------------------- */
static const uint8_t wire[] =
{
    0x00, 0xFF,                                 /* noise          */
    0xA5, 0x03, 0x10, 0x20, 0x30, 0x9C,         /* good           */
    0xA5, 0x02, 0x01, 0x02, 0x00,               /* wrong checksum */
    0xA5, 0x40,                                 /* wrong length   */
    0xA5, 0x04, 0xA5, 0xA5, 0x01, 0x02, 0xAE,   /* good           */
    0xA5, 0x01, 0x7F, 0x7F                      /* good           */
};

static uint32_t tx_sum;
static uint32_t tx_count;

/* the other end of the line: takes a byte that has left the shifter */
static void bench_shift_out(void)
{
    if (!READ_BIT(UART1->SR, UART_SR_TXE))
    {
        tx_sum += (tx_count + 1U) * UART1->TDR;
        tx_count++;
        SET_BIT(UART1->SR, UART_SR_TXE);
    }
}

int main(void)
{
    uart_init(BAUDRATE);

    for (size_t i = 0; i < sizeof(wire); i++)
    {
        UART1->RDR = wire[i];
        SET_BIT(UART1->SR, UART_SR_RXNE);
        UART1_IRQHandler();
        bench_shift_out();
        if ((i % 5U) == 4U)
        {
            frame_task();
        }
    }
    frame_task();

    while (READ_BIT(UART1->CR, UART_CR_TXIE))
    {
        UART1_IRQHandler();
        bench_shift_out();
    }

    if (frame.good != 3U || frame.bad != 2U || rx_overruns != 0U || tx_count != 12U)
    {
        return 1;
    }
    return (int)((frame.payload_sum + tx_sum + UART1->BRR) & 0xFFU);
}
