/*
 * Driver for a combined pressure/temperature sensor on an I2C bus.
 *
 * Layers:
 *   i2c_*     bit-banged bus master on two open-drain lines
 *   baro_*    sensor driver: register map, configuration, calibration
 *   sim_*     bench: a slave device decoding the lines, edge by edge
 */

#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

/* ------------------------------------------------------------------ bus -- */

typedef struct i2c_pins {
    void (*set)(void *ctx, bool scl, bool sda);     /* true: released */
    bool (*get_sda)(void *ctx);
    void *ctx;
} i2c_pins_t;

typedef enum { BARO_OK = 0, BARO_E_NACK, BARO_E_ID, BARO_E_TIMEOUT, BARO_E_CALIB } baro_err_t;

static void i2c_start(const i2c_pins_t *b)
{
    b->set(b->ctx, false, true);
    b->set(b->ctx, true, true);
    b->set(b->ctx, true, false);
    b->set(b->ctx, false, false);
}

static void i2c_stop(const i2c_pins_t *b)
{
    b->set(b->ctx, false, false);
    b->set(b->ctx, true, false);
    b->set(b->ctx, true, true);
}

static bool i2c_bit(const i2c_pins_t *b, bool out)
{
    bool in;

    b->set(b->ctx, false, out);
    b->set(b->ctx, true, out);
    in = b->get_sda(b->ctx);
    b->set(b->ctx, false, out);
    return in;
}

/* Returns true if the slave acknowledged. */
static bool i2c_write_byte(const i2c_pins_t *b, uint8_t v)
{
    for (uint8_t mask = 0x80; mask != 0; mask >>= 1)
        i2c_bit(b, (v & mask) != 0);
    return !i2c_bit(b, true);
}

static uint8_t i2c_read_byte(const i2c_pins_t *b, bool ack)
{
    uint8_t v = 0;

    for (int i = 0; i < 8; i++)
        v = (uint8_t)(v << 1 | i2c_bit(b, true));
    i2c_bit(b, !ack);
    return v;
}

/* -------------------------------------------------------------- registers -- */

#define BARO_ADDR           0x76u
#define BARO_CHIP_ID        0x58u

enum {
    REG_CALIB     = 0x88,       /* 16 bytes, little-endian words */
    REG_ID        = 0xD0,
    REG_STATUS    = 0xF3,
    REG_CTRL_MEAS = 0xF4,
    REG_CONFIG    = 0xF5,
    REG_DATA      = 0xF7        /* 3 bytes pressure, 3 bytes temperature */
};

enum { MODE_SLEEP = 0, MODE_FORCED = 1, MODE_NORMAL = 3 };

/* The driver's view of the control registers.  The wire format is produced
 * by the pack functions; the order of bit-fields is up to the compiler. */
struct ctrl_meas {
    unsigned mode   : 2;
    unsigned osrs_p : 3;
    unsigned osrs_t : 3;
};

struct config {
    unsigned spi3w_en : 1;
    unsigned filter   : 3;
    unsigned t_sb     : 3;
};

static uint8_t pack_ctrl_meas(struct ctrl_meas r)
{
    return (uint8_t)(r.osrs_t << 5 | r.osrs_p << 2 | r.mode);
}

static struct ctrl_meas unpack_ctrl_meas(uint8_t v)
{
    struct ctrl_meas r = { .mode = v & 3u, .osrs_p = v >> 2 & 7u, .osrs_t = v >> 5 & 7u };
    return r;
}

static uint8_t pack_config(struct config r)
{
    return (uint8_t)(r.t_sb << 5 | r.filter << 2 | r.spi3w_en);
}

/* ----------------------------------------------------------------- driver -- */

typedef struct baro {
    const i2c_pins_t *bus;
    uint8_t           addr;
    struct ctrl_meas  ctrl;
    struct {
        uint16_t t1;
        int16_t  t2, t3;
        uint16_t p1;
        int16_t  p2, p3, p4, p5;
    } cal;
} baro_t;

typedef struct baro_sample {
    int32_t  centi_celsius;
    uint32_t pascal;
} baro_sample_t;

static baro_err_t baro_read(const baro_t *dev, uint8_t reg, uint8_t *buf, size_t n)
{
    baro_err_t err = BARO_E_NACK;

    i2c_start(dev->bus);
    if (!i2c_write_byte(dev->bus, (uint8_t)(dev->addr << 1)) || !i2c_write_byte(dev->bus, reg))
        goto stop;
    i2c_start(dev->bus);                /* repeated start */
    if (!i2c_write_byte(dev->bus, (uint8_t)(dev->addr << 1 | 1)))
        goto stop;
    while (n-- > 0)
        *buf++ = i2c_read_byte(dev->bus, n > 0);
    err = BARO_OK;
stop:
    i2c_stop(dev->bus);
    return err;
}

static baro_err_t baro_write(const baro_t *dev, uint8_t reg, uint8_t value)
{
    bool ok;

    i2c_start(dev->bus);
    ok = i2c_write_byte(dev->bus, (uint8_t)(dev->addr << 1))
      && i2c_write_byte(dev->bus, reg)
      && i2c_write_byte(dev->bus, value);
    i2c_stop(dev->bus);
    return ok ? BARO_OK : BARO_E_NACK;
}

static uint16_t get_u16(const uint8_t *p) { return (uint16_t)(p[0] | p[1] << 8); }
static int16_t get_s16(const uint8_t *p)
{
    int32_t v = get_u16(p);
    return (int16_t)(v >= 0x8000 ? v - 0x10000 : v);
}

static baro_err_t baro_init(baro_t *dev, const i2c_pins_t *bus, uint8_t addr)
{
    uint8_t raw[16];
    baro_err_t err;

    dev->bus = bus;
    dev->addr = addr;
    dev->ctrl = (struct ctrl_meas){ .mode = MODE_SLEEP, .osrs_p = 3, .osrs_t = 1 };

    if ((err = baro_read(dev, REG_ID, raw, 1)) != BARO_OK)
        return err;
    if (raw[0] != BARO_CHIP_ID)
        return BARO_E_ID;
    if ((err = baro_read(dev, REG_CALIB, raw, sizeof raw)) != BARO_OK)
        return err;
    dev->cal.t1 = get_u16(raw);
    dev->cal.t2 = get_s16(raw + 2);
    dev->cal.t3 = get_s16(raw + 4);
    dev->cal.p1 = get_u16(raw + 6);
    dev->cal.p2 = get_s16(raw + 8);
    dev->cal.p3 = get_s16(raw + 10);
    dev->cal.p4 = get_s16(raw + 12);
    dev->cal.p5 = get_s16(raw + 14);
    if (dev->cal.p1 == 0)               /* it is a divisor */
        return BARO_E_CALIB;
    return baro_write(dev, REG_CONFIG, pack_config((struct config){ .filter = 2, .t_sb = 5 }));
}

/* Second-order compensation in integers.  `t_fine` carries the temperature in
 * 1/5120 degrees to the pressure formula. */
static int32_t compensate_temperature(const baro_t *dev, int32_t adc, int32_t *t_fine)
{
    int32_t d = adc / 16 - dev->cal.t1;
    int32_t v1 = d * dev->cal.t2 / 1024;
    int32_t v2 = (int32_t)((int64_t)d * d / 4096 * dev->cal.t3 / 16384);

    *t_fine = v1 + v2;
    return (*t_fine * 5 + 128) / 256;
}

static uint32_t compensate_pressure(const baro_t *dev, int32_t adc, int32_t t_fine)
{
    int64_t t = t_fine - 128000;        /* relative to 25 degrees */
    int64_t offset = t * t / 32768 * dev->cal.p3 / 4096 + t * dev->cal.p2 / 8 + (int64_t)dev->cal.p4 * 65536;
    int64_t scale = (int64_t)dev->cal.p1 * 32768 + t * dev->cal.p5 / 64;
    int64_t num = ((int64_t)1048576 - adc) * 4096 * 6250 - offset * 16;

    return (uint32_t)(num / scale / 16);
}

static baro_err_t baro_measure(baro_t *dev, baro_sample_t *out)
{
    uint8_t raw[6], status;
    int32_t t_fine;
    int tries;
    baro_err_t err;

    dev->ctrl.mode = MODE_FORCED;
    if ((err = baro_write(dev, REG_CTRL_MEAS, pack_ctrl_meas(dev->ctrl))) != BARO_OK)
        return err;
    for (tries = 0;; tries++) {
        if ((err = baro_read(dev, REG_STATUS, &status, 1)) != BARO_OK)
            return err;
        if (!(status & 0x08))
            break;
        if (tries == 10)
            return BARO_E_TIMEOUT;
    }
    if ((err = baro_read(dev, REG_DATA, raw, sizeof raw)) != BARO_OK)
        return err;
    out->centi_celsius = compensate_temperature(
        dev, (int32_t)raw[3] << 12 | (int32_t)raw[4] << 4 | raw[5] >> 4, &t_fine);
    out->pascal = compensate_pressure(
        dev, (int32_t)raw[0] << 12 | (int32_t)raw[1] << 4 | raw[2] >> 4, t_fine);
    return BARO_OK;
}

/* ------------------------------------------------------------------ bench -- */

typedef struct sim {
    uint8_t  regs[256];
    bool     scl, sda;          /* as driven by the master */
    bool     pull;              /* slave holds SDA low */
    bool     sending;           /* the current byte comes from the slave */
    enum { S_IDLE, S_ADDR, S_REG, S_WRITE, S_READ, S_IGNORE } state;
    uint8_t  shift, pointer;
    int      bit;               /* clocks seen in the current byte */
    int      busy;              /* status reads until a conversion is done */
    int      conversion;        /* number of the current one; -1: broken */
    uint32_t edges;
} sim_t;

static void sim_convert(sim_t *s)
{
    uint32_t p = 415148u + (uint32_t)s->conversion * 7919u;
    uint32_t t = 519888u - (uint32_t)s->conversion * 6151u;

    s->conversion++;
    for (int i = 0; i < 2; i++) {
        uint32_t v = i ? t : p;
        s->regs[REG_DATA + 3 * i] = (uint8_t)(v >> 12);
        s->regs[REG_DATA + 3 * i + 1] = (uint8_t)(v >> 4);
        s->regs[REG_DATA + 3 * i + 2] = (uint8_t)(v << 4);
    }
}

/* A whole byte has arrived; decides about the acknowledge bit. */
static bool sim_byte(sim_t *s, uint8_t v)
{
    switch (s->state) {
    case S_ADDR:
        if (v >> 1 != BARO_ADDR) {
            s->state = S_IGNORE;
            return false;
        }
        s->state = v & 1 ? S_READ : S_REG;
        return true;
    case S_REG:
        s->pointer = v;
        s->state = S_WRITE;
        return true;
    case S_WRITE:
        s->regs[s->pointer] = v;
        if (s->pointer == REG_CTRL_MEAS && unpack_ctrl_meas(v).mode == MODE_FORCED) {
            s->busy = s->conversion < 0 ? 1000 : 2 + (int)unpack_ctrl_meas(v).osrs_p;
            s->regs[REG_STATUS] = 0x08;
        }
        s->pointer++;
        return true;
    default:
        return false;
    }
}

static uint8_t sim_fetch(sim_t *s)
{
    if (s->pointer == REG_STATUS && s->busy > 0 && --s->busy == 0) {
        s->regs[REG_STATUS] = 0;
        sim_convert(s);
    }
    return s->regs[s->pointer++];
}

static void sim_set(void *ctx, bool scl, bool sda)
{
    sim_t *s = ctx;
    bool was_scl = s->scl, was_sda = s->sda;

    s->scl = scl;
    s->sda = sda;
    s->edges += (was_scl != scl) + (was_sda != sda);
    if (was_scl && scl && was_sda != sda) {     /* start or stop */
        s->state = sda ? S_IDLE : S_ADDR;
        s->bit = -1;
        s->pull = s->sending = false;
        return;
    }
    if (!was_scl && scl && !s->sending && s->bit >= 0 && s->bit < 8)
        s->shift = (uint8_t)(s->shift << 1 | sda);
    if (!was_scl && scl && s->sending && s->bit == 8 && sda)
        s->state = S_IGNORE;                    /* master is done */
    if (was_scl && !scl && s->state != S_IDLE && s->state != S_IGNORE) {
        s->bit = s->bit == 8 ? 0 : s->bit + 1;
        if (s->bit == 0) {
            s->sending = s->state == S_READ;
            if (s->sending)
                s->shift = sim_fetch(s);
        }
        if (s->bit == 8)
            s->pull = !s->sending && sim_byte(s, s->shift);
        else
            s->pull = s->sending && !(s->shift >> (7 - s->bit) & 1);
    } else if (was_scl && !scl) {
        s->pull = false;
    }
}

static bool sim_get_sda(void *ctx)
{
    const sim_t *s = ctx;
    return s->sda && !s->pull;
}

int main(void)
{
    static const int16_t words[8] = { 27504, 26435, -1000, 36, -106, 28, 140, 30 };
    static sim_t sim = { .scl = true, .sda = true, .state = S_IDLE };
    const i2c_pins_t bus = { sim_set, sim_get_sda, &sim };
    baro_t dev;
    baro_sample_t sample;
    uint32_t h = 2166136261u;

    if (baro_init(&dev, &bus, BARO_ADDR) != BARO_E_ID)
        return 1;
    sim.regs[REG_ID] = BARO_CHIP_ID;
    if (baro_init(&dev, &bus, BARO_ADDR) != BARO_E_CALIB)
        return 2;
    for (int i = 0; i < 8; i++) {
        uint16_t w = (uint16_t)words[i];
        sim.regs[REG_CALIB + 2 * i] = (uint8_t)w;
        sim.regs[REG_CALIB + 2 * i + 1] = (uint8_t)(w >> 8);
    }
    if (baro_init(&dev, &bus, 0x77) != BARO_E_NACK)
        return 3;
    if (baro_init(&dev, &bus, BARO_ADDR) != BARO_OK || sim.regs[REG_CONFIG] != 0xA8)
        return 4;
    if (dev.cal.t3 != -1000 || dev.cal.p2 != -106)
        return 5;

    for (int i = 0; i < 12; i++) {
        if (baro_measure(&dev, &sample) != BARO_OK)
            return 6;
        if (i == 0 && (sample.centi_celsius < 2400 || sample.centi_celsius > 2600))
            return 7;
        h = (h ^ (uint32_t)sample.centi_celsius) * 16777619u;
        h = (h ^ sample.pascal) * 16777619u;
    }
    if (sim.regs[REG_CTRL_MEAS] != 0x2D)
        return 8;
    sim.conversion = -1;
    if (baro_measure(&dev, &sample) != BARO_E_TIMEOUT)
        return 9;
    h = (h ^ sim.edges) * 16777619u;
    return 10 + (int)((h ^ h >> 16) % 240u);
}
