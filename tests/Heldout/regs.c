/*
 * Timer and GPIO peripherals accessed through memory-mapped register blocks,
 * in the style of a vendor header plus a thin HAL.  A tiny simulator behind
 * the registers advances the counter and drives the output pin in PWM mode.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define __IO volatile
#define __I  volatile const

/* ---- "device header" ---- */

typedef struct {
    __IO uint32_t MODER;        /* 0x00: two bits per pin */
    __IO uint32_t AFR[2];       /* 0x04: four bits per pin */
    __IO uint32_t IDR;          /* 0x0C */
    __IO uint32_t ODR;          /* 0x10 */
    __IO uint32_t BSRR;         /* 0x14: low half sets, high half resets */
} GPIO_TypeDef;

typedef struct {
    __IO uint32_t CR1;          /* 0x00 */
    __IO uint32_t SR;           /* 0x04 */
    __IO uint32_t CNT;          /* 0x08 */
    __IO uint32_t PSC;          /* 0x0C */
    __IO uint32_t ARR;          /* 0x10 */
         uint32_t RESERVED[3];
    __IO uint32_t CCR[4];       /* 0x20 */
} TIM_TypeDef;

_Static_assert(offsetof(GPIO_TypeDef, BSRR) == 0x14, "GPIO layout");
_Static_assert(offsetof(TIM_TypeDef, CCR) == 0x20, "TIM layout");

static uint32_t gpio_block[sizeof(GPIO_TypeDef) / sizeof(uint32_t)];
static uint32_t tim_block[sizeof(TIM_TypeDef) / sizeof(uint32_t)];

#define GPIOA ((GPIO_TypeDef *)gpio_block)
#define TIM2  ((TIM_TypeDef *)tim_block)

#define TIM_CR1_CEN_Pos   0u
#define TIM_CR1_CEN       (1u << TIM_CR1_CEN_Pos)
#define TIM_CR1_OPM       (1u << 3)
#define TIM_CR1_CKD_Pos   8u
#define TIM_CR1_CKD_Msk   (3u << TIM_CR1_CKD_Pos)
#define TIM_SR_UIF        (1u << 0)
#define TIM_SR_CCIF(ch)   (1u << ((ch) + 1u))

#define SET_BIT(reg, bit)        ((reg) |= (bit))
#define CLEAR_BIT(reg, bit)      ((reg) &= ~(bit))
#define READ_BIT(reg, bit)       ((reg) & (bit))
#define MODIFY_REG(reg, msk, v)  ((reg) = (((reg) & ~(msk)) | (v)))

/* ---- HAL ---- */

enum pin_mode { PIN_IN = 0, PIN_OUT = 1, PIN_AF = 2, PIN_ANALOG = 3 };

static void gpio_mode(GPIO_TypeDef *g, unsigned pin, enum pin_mode mode)
{
    MODIFY_REG(g->MODER, 3u << (2 * pin), (uint32_t)mode << (2 * pin));
}

static void gpio_af(GPIO_TypeDef *g, unsigned pin, unsigned af)
{
    unsigned sh = 4 * (pin & 7u);
    MODIFY_REG(g->AFR[pin >> 3], 0xFu << sh, af << sh);
}

static void gpio_write(GPIO_TypeDef *g, unsigned pin, bool high)
{
    g->BSRR = high ? 1u << pin : 1u << (pin + 16);
}

static void tim_pwm_init(TIM_TypeDef *t, unsigned ch, uint32_t psc,
                         uint32_t period, uint32_t duty)
{
    CLEAR_BIT(t->CR1, TIM_CR1_CEN);
    t->PSC = psc - 1;
    t->ARR = period - 1;
    t->CCR[ch] = duty;
    t->CNT = 0;
    t->SR = 0;
    MODIFY_REG(t->CR1, TIM_CR1_CKD_Msk, 2u << TIM_CR1_CKD_Pos);
    SET_BIT(t->CR1, TIM_CR1_CEN);
}

/* ---- simulated silicon, one input clock at a time ---- */

static void sim_clock(void)
{
    static uint32_t prescale;
    GPIO_TypeDef *g = GPIOA;
    TIM_TypeDef *t = TIM2;

    uint32_t bs = g->BSRR;
    g->ODR = (g->ODR & ~(bs >> 16)) | (bs & 0xFFFFu);
    g->BSRR = 0;

    if (READ_BIT(t->CR1, TIM_CR1_CEN) && prescale++ >= t->PSC) {
        prescale = 0;
        if (t->CNT >= t->ARR) {
            t->CNT = 0;
            SET_BIT(t->SR, TIM_SR_UIF);
            if (READ_BIT(t->CR1, TIM_CR1_OPM))
                CLEAR_BIT(t->CR1, TIM_CR1_CEN);
        } else {
            t->CNT++;
        }
        if (t->CNT == t->CCR[0])
            SET_BIT(t->SR, TIM_SR_CCIF(0));
    }

    uint32_t in = 0;
    for (unsigned pin = 0; pin < 16; pin++) {
        uint32_t level = 0;
        switch (g->MODER >> (2 * pin) & 3u) {
        case PIN_OUT:
            level = g->ODR >> pin & 1u;
            break;
        case PIN_AF:
            if ((g->AFR[pin >> 3] >> (4 * (pin & 7u)) & 0xFu) == 1)
                level = t->CNT < t->CCR[0];
            break;
        }
        in |= level << pin;
    }
    g->IDR = in;
}

int main(void)
{
    enum { LED = 3, PWM = 10 };
    unsigned high = 0, periods = 0, led_on = 0;

    gpio_mode(GPIOA, LED, PIN_OUT);
    gpio_mode(GPIOA, PWM, PIN_AF);
    gpio_af(GPIOA, PWM, 1);
    if (GPIOA->MODER != (1u << 6 | 2u << 20) || GPIOA->AFR[1] != 0x100u)
        return 1;

    tim_pwm_init(TIM2, 0, 4, 25, 8);
    for (int clk = 0; clk < 1000; clk++) {
        sim_clock();
        high += GPIOA->IDR >> PWM & 1u;
        led_on += GPIOA->IDR >> LED & 1u;
        if (READ_BIT(TIM2->SR, TIM_SR_UIF)) {
            CLEAR_BIT(TIM2->SR, TIM_SR_UIF);
            periods++;
            gpio_write(GPIOA, LED, periods % 2);
        }
    }
    if (periods != 10 || high != 10 * 8 * 4)
        return 2;
    if (!READ_BIT(TIM2->SR, TIM_SR_CCIF(0)))
        return 3;

    /* One-pulse mode stops by itself. */
    SET_BIT(TIM2->CR1, TIM_CR1_OPM);
    for (int clk = 0; clk < 200; clk++)
        sim_clock();
    if (READ_BIT(TIM2->CR1, TIM_CR1_CEN) || TIM2->CNT != 0)
        return 4;

    return (int)((high + led_on + (TIM2->CR1 >> TIM_CR1_CKD_Pos)) % 121) + 5;
}
