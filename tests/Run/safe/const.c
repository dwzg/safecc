/* `const` objects of static storage duration (C17 6.7.3p6): a table of
   CRC-8 remainders, a string, and limits. They are read, never assigned;
   after start-up they are read-only. */
static const unsigned char crc_table[16] = {
    0x00, 0x07, 0x0e, 0x09, 0x1c, 0x1b, 0x12, 0x15,
    0x38, 0x3f, 0x36, 0x31, 0x24, 0x23, 0x2a, 0x2d
};
const char message[] = "safecc";
const int limit = 5;
static const unsigned scale = 1000000007u;
const short days[12] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
static const _Bool flags[3] = {1, 0, 1};

static unsigned crc8(unsigned crc, unsigned char byte) {
    crc ^= byte;
    crc = ((crc << 4) & 0xffu) ^ crc_table[crc >> 4];
    crc = ((crc << 4) & 0xffu) ^ crc_table[crc >> 4];
    return crc;
}

static int day_of_year(int month, int day) {
    static const int first = 1;
    int n = day;
    for (int m = first; m < month; m++) n += days[m - 1];
    return n;
}

int main(void) {
    unsigned crc = 0;
    for (int i = 0; i < (int)sizeof message - 1; i++)
        crc = crc8(crc, (unsigned char)message[i]);
    const int local = limit * 2;
    int n = day_of_year(3, 14) + local;
    int f = 0;
    for (int i = 0; i < 3; i++) f = f * 2 + flags[i];
    return (int)((crc + (unsigned)n + (unsigned)f + (unsigned)(scale % 97)) & 127u);
}
