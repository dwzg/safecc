/* Checksums: table-driven reflected CRC-32, bitwise CRC-16/CCITT, and
 * Adler-32, all with an incremental interface.  Verified on the usual
 * "123456789" check values, on split updates and by the CRC residue. */
#include <stddef.h>
#include <stdint.h>

static uint32_t crc32_table[256];

static void crc32_init(void)
{
    uint32_t i, c;
    int k;

    for (i = 0; i < 256; i++) {
        c = i;
        for (k = 0; k < 8; k++)
            c = c & 1 ? 0xEDB88320u ^ (c >> 1) : c >> 1;
        crc32_table[i] = c;
    }
}

static uint32_t crc32_update(uint32_t crc, const void *data, size_t n)
{
    const uint8_t *p = data;

    crc = ~crc;
    while (n--)
        crc = crc32_table[(crc ^ *p++) & 0xFF] ^ (crc >> 8);
    return ~crc;
}

static uint32_t crc16_update(uint32_t crc, const void *data, size_t n)
{
    const uint8_t *p = data;
    int k;

    while (n--) {
        crc ^= (uint32_t)*p++ << 8;
        for (k = 0; k < 8; k++)
            crc = crc & 0x8000 ? crc << 1 ^ 0x1021 : crc << 1;
        crc &= 0xFFFF;
    }
    return crc;
}

#define ADLER_MOD 65521u
#define ADLER_NMAX 5552         /* additions before the sums can overflow */

static uint32_t adler32_update(uint32_t adler, const void *data, size_t n)
{
    const uint8_t *p = data;
    uint32_t a = adler & 0xFFFF, b = adler >> 16;

    while (n) {
        size_t chunk = n < ADLER_NMAX ? n : ADLER_NMAX;

        n -= chunk;
        while (chunk >= 4) {
            b += a += p[0];
            b += a += p[1];
            b += a += p[2];
            b += a += p[3];
            p += 4;
            chunk -= 4;
        }
        while (chunk--)
            b += a += *p++;
        a %= ADLER_MOD;
        b %= ADLER_MOD;
    }
    return b << 16 | a;
}

struct algo {
    const char *name;
    uint32_t (*update)(uint32_t, const void *, size_t);
    uint32_t seed;
    uint32_t check;
};

static const struct algo algos[] = {
    { "crc32",   crc32_update,   0,      0xCBF43926 },
    { "crc16",   crc16_update,   0xFFFF, 0x29B1 },
    { "adler32", adler32_update, 1,      0x091E01DE },
};
#define NALGO ((int)(sizeof algos / sizeof algos[0]))

int main(void)
{
    static uint8_t big[12000];
    static const char digits[] = "123456789";
    uint32_t mix = 0;
    uint32_t lfsr = 0xACE1;
    size_t i, cut;
    int a;

    crc32_init();
    for (i = 0; i < sizeof big; i++) {
        lfsr = lfsr >> 1 ^ (-(lfsr & 1) & 0xB400u);
        big[i] = (uint8_t)lfsr;
    }

    for (a = 0; a < NALGO; a++) {
        const struct algo *al = &algos[a];
        uint32_t whole;

        if (al->update(al->seed, digits, 9) != al->check)
            return 1 + a;
        whole = al->update(al->seed, big, sizeof big);
        for (cut = 0; cut <= sizeof big; cut += 1999) {
            uint32_t part = al->update(al->seed, big, cut);
            if (al->update(part, big + cut, sizeof big - cut) != whole)
                return 10 + a;
        }
        /* any single-bit error must change the sum */
        for (i = 0; i < 64; i++) {
            big[i * 187] ^= (uint8_t)(1u << (i % 8));
            if (al->update(al->seed, big, sizeof big) == whole)
                return 20 + a;
            big[i * 187] ^= (uint8_t)(1u << (i % 8));
        }
        mix = mix * 65599u + whole;
    }

    /* Message followed by its own CRC gives a constant residue. */
    {
        uint8_t msg[13];
        uint32_t c = crc32_update(0, digits, 9);

        for (i = 0; i < 9; i++)
            msg[i] = (uint8_t)digits[i];
        for (i = 0; i < 4; i++)
            msg[9 + i] = (uint8_t)(c >> (8 * i));
        if (crc32_update(0, msg, sizeof msg) != 0x2144DF1Cu)
            return 30;
    }
    return (int)(mix % 90) + 31;
}
