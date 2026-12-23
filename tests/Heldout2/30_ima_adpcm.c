/* IMA ADPCM, block format as used in WAV files (mono, 4 bits per sample).
 * The test signal is a chirp with a decaying envelope from an integer
 * oscillator, so that no floating point is needed anywhere. */
#include <stdint.h>
#include <stddef.h>

typedef int16_t sample;

static const int16_t step_table[89] = {
    7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45,
    50, 55, 60, 66, 73, 80, 88, 97, 107, 118, 130, 143, 157, 173, 190, 209, 230,
    253, 279, 307, 337, 371, 408, 449, 494, 544, 598, 658, 724, 796, 876, 963,
    1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272, 2499, 2749, 3024, 3327,
    3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493, 10442,
    11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086, 29794,
    32767
};
static const int8_t index_table[8] = { -1, -1, -1, -1, 2, 4, 6, 8 };

struct codec {
    int predictor;
    int index;
};

static int clamp(int v, int lo, int hi) { return v < lo ? lo : v > hi ? hi : v; }

/* Shared by both directions, so that the encoder tracks the decoder. */
static sample decode_nibble(struct codec *c, unsigned code)
{
    int step = step_table[c->index];
    int diff = step >> 3;

    if (code & 1) diff += step >> 2;
    if (code & 2) diff += step >> 1;
    if (code & 4) diff += step;
    if (code & 8) diff = -diff;
    c->predictor = clamp(c->predictor + diff, INT16_MIN, INT16_MAX);
    c->index = clamp(c->index + index_table[code & 7], 0, 88);
    return (sample)c->predictor;
}

static unsigned encode_nibble(struct codec *c, sample s)
{
    int step = step_table[c->index];
    int diff = s - c->predictor;
    unsigned code = 0;

    if (diff < 0) {
        code = 8;
        diff = -diff;
    }
    if (diff >= step) { code |= 4; diff -= step; }
    if (diff >= step >> 1) { code |= 2; diff -= step >> 1; }
    if (diff >= step >> 2) code |= 1;
    decode_nibble(c, code);
    return code;
}

/* A block holds a 4-byte header with the first sample, then two samples per
 * byte, low nibble first. */
#define BLOCK_BYTES   256
#define BLOCK_SAMPLES ((BLOCK_BYTES - 4) * 2 + 1)

static void encode_block(struct codec *c, const sample *in, uint8_t *out)
{
    uint16_t first = (uint16_t)in[0];
    int i;

    c->predictor = in[0];
    out[0] = (uint8_t)first;
    out[1] = (uint8_t)(first >> 8);
    out[2] = (uint8_t)c->index;
    out[3] = 0;
    in++;
    for (i = 4; i < BLOCK_BYTES; i++) {
        unsigned lo = encode_nibble(c, *in++);
        unsigned hi = encode_nibble(c, *in++);
        out[i] = (uint8_t)(lo | hi << 4);
    }
}

/* Returns 0, or -1 for an invalid header. */
static int decode_block(const uint8_t *in, sample *out)
{
    struct codec c;
    int i;

    c.predictor = in[0] | in[1] << 8;
    if (c.predictor >= 0x8000)
        c.predictor -= 0x10000;
    c.index = in[2];
    if (c.index > 88 || in[3] != 0)
        return -1;
    *out++ = (sample)c.predictor;
    for (i = 4; i < BLOCK_BYTES; i++) {
        *out++ = decode_nibble(&c, in[i] & 15u);
        *out++ = decode_nibble(&c, in[i] >> 4);
    }
    return 0;
}

/* ---------------------------------------------------------------- signal */

/* Quarter-wave parabola approximation of a sine; phase is a 16-bit turn. */
static int isin(uint32_t phase)
{
    int32_t x = (int32_t)(phase & 0x7FFF) - 0x4000;     /* half a turn, centred */
    int32_t y = 32767 - (x * x >> 13);
    return phase & 0x8000 ? -y : y;
}

static void synthesise(sample *out, int n)
{
    uint32_t phase = 0, freq = 300, noise = 1;
    int32_t env = 30000;
    int i;

    for (i = 0; i < n; i++) {
        int32_t v = isin(phase) * (env >> 4) / 2048;
        noise = noise * 69069u + 5u;
        v += (int32_t)(noise >> 25) - 64;
        out[i] = (sample)clamp(v, INT16_MIN, INT16_MAX);
        phase += freq;
        if (i % 16 == 15)
            freq += 3;
        env -= env / 4096;
        if (i == n / 2)
            env = 30000;                /* a second attack */
    }
}

/* ---------------------------------------------------------------- quality */

static uint32_t ilog2_x100(uint64_t v)
{
    /* integer part from the position of the top bit, linear in between */
    int top = 0;
    while (v >> top > 1)
        top++;
    return (uint32_t)top * 100 + (uint32_t)(((v - ((uint64_t)1 << top)) * 100) >> top);
}

#define BLOCKS 10

int main(void)
{
    static sample pcm[BLOCKS * BLOCK_SAMPLES], out[BLOCKS * BLOCK_SAMPLES];
    static uint8_t coded[BLOCKS][BLOCK_BYTES];
    const int n = BLOCKS * BLOCK_SAMPLES;
    struct codec enc = { 0, 0 };
    uint64_t signal = 0, error = 0;
    uint32_t crc = 0xFFFFFFFFu, snr;
    int i, b, peak_error = 0, extremes = 0;

    synthesise(pcm, n);
    for (b = 0; b < BLOCKS; b++)
        encode_block(&enc, pcm + b * BLOCK_SAMPLES, coded[b]);
    for (b = BLOCKS - 1; b >= 0; b--)           /* blocks are independent */
        if (decode_block(coded[b], out + b * BLOCK_SAMPLES) != 0)
            return 1;

    for (i = 0; i < n; i++) {
        int e = pcm[i] - out[i];
        signal += (uint64_t)((int64_t)pcm[i] * pcm[i]);
        error += (uint64_t)((int64_t)e * e);
        if (e < 0)
            e = -e;
        if (e > peak_error)
            peak_error = e;
        extremes += pcm[i] > 20000 || pcm[i] < -20000;
    }
    /* in hundredths of a bit; 3.32 bits are 10 dB */
    snr = ilog2_x100(signal) - ilog2_x100(error);
    if (snr < 800 || extremes < 100)
        return 2;
    if (pcm[0] != out[0] || decode_block((const uint8_t[BLOCK_BYTES]){ 0, 0, 89, 0 }, out) != -1)
        return 3;

    /* a decoder must follow saturation exactly */
    {
        struct codec c = { 32000, 88 };
        if (decode_nibble(&c, 7) != 32767 || c.index != 88 || decode_nibble(&c, 15) != -28669
            || decode_nibble(&c, 0) != -24574 || c.index != 87)
            return 4;
    }

    for (b = 0; b < BLOCKS; b++) {
        for (i = 0; i < BLOCK_BYTES; i++) {
            int k;
            crc ^= coded[b][i];
            for (k = 0; k < 8; k++)
                crc = crc & 1 ? crc >> 1 ^ 0xEDB88320u : crc >> 1;
        }
    }
    crc = crc * 31 + snr;
    crc = crc * 31 + (uint32_t)peak_error;
    return 5 + (int)((crc ^ crc >> 16) % 245u);
}
