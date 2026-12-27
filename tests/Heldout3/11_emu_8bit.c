// mini6502.c -- a weekend 6502 core
//
// Only the documented opcodes I needed so far, no decimal mode, cycle
// counts without the page crossing penalty. Memory is flat 64K, with a
// "console" at $F001 that collects what the program prints.

#include <stdint.h>
#include <stddef.h>

typedef uint8_t  byte;
typedef uint16_t word;

#define FLAG_C 0x01
#define FLAG_Z 0x02
#define FLAG_I 0x04
#define FLAG_B 0x10
#define FLAG_U 0x20
#define FLAG_V 0x40
#define FLAG_N 0x80

struct cpu {
    byte a, x, y, sp, p;
    word pc;
    unsigned long cycles;
    int halted;
};

static byte ram[0x10000];
static char console[64];
static unsigned console_len;
static struct cpu cpu;

// --------------------------------------------------------------- bus

static byte rd(word addr)
{
    return ram[addr];
}

static void wr(word addr, byte v)
{
    if (addr == 0xF001) {
        if (console_len < sizeof(console) - 1)
            console[console_len++] = (char)v;
        return;
    }
    ram[addr] = v;
}

static byte fetch(void)     { return rd(cpu.pc++); }
static word fetch16(void)   { word lo = fetch(); return (word)(lo | fetch() << 8); }
static void push(byte v)    { wr(0x100 | cpu.sp--, v); }
static byte pull(void)      { return rd(0x100 | ++cpu.sp); }

static void flag(byte f, int on)
{
    if (on) cpu.p |= f;
    else    cpu.p &= (byte)~f;
}

static byte nz(byte v)
{
    flag(FLAG_Z, v == 0);
    flag(FLAG_N, v & 0x80);
    return v;
}

// --------------------------------------------------------------- addressing

enum mode { IMP, ACC, IMM, ZP, ZPX, ABS, ABX, ABY, IZY, REL };

static word address(enum mode m)
{
    word t;
    switch (m) {
    case IMM: return cpu.pc++;
    case ZP:  return fetch();
    case ZPX: return (byte)(fetch() + cpu.x);
    case ABS: return fetch16();
    case ABX: return (word)(fetch16() + cpu.x);
    case ABY: return (word)(fetch16() + cpu.y);
    case IZY:
        t = fetch();
        t = (word)(rd(t) | rd((byte)(t + 1)) << 8);
        return (word)(t + cpu.y);
    case REL:
        t = fetch();
        return (word)(cpu.pc + (t < 0x80 ? t : t - 0x100));
    case IMP:
    case ACC:
        break;
    }
    return 0;
}

// --------------------------------------------------------------- instructions
// ea is the effective address, m tells shifts whether they work on A

typedef void op_fn(word ea, enum mode m);

static void add(byte v)
{
    unsigned sum = (unsigned)cpu.a + v + (cpu.p & FLAG_C);
    flag(FLAG_C, sum > 0xFF);
    flag(FLAG_V, ~(cpu.a ^ v) & (cpu.a ^ sum) & 0x80);
    cpu.a = nz((byte)sum);
}

static void compare(byte reg, byte v)
{
    flag(FLAG_C, reg >= v);
    nz((byte)(reg - v));
}

static byte shift_get(word ea, enum mode m)         { return m == ACC ? cpu.a : rd(ea); }
static void shift_put(word ea, enum mode m, byte v) { nz(v); if (m == ACC) cpu.a = v; else wr(ea, v); }

static void branch(word ea, int taken)
{
    if (taken) {
        cpu.pc = ea;
        cpu.cycles++;
    }
}

#define OP(name) static void op_##name(word ea, enum mode m)
#define UNUSED   (void)ea, (void)m

OP(lda) { (void)m; cpu.a = nz(rd(ea)); }
OP(ldx) { (void)m; cpu.x = nz(rd(ea)); }
OP(ldy) { (void)m; cpu.y = nz(rd(ea)); }
OP(sta) { (void)m; wr(ea, cpu.a); }
OP(stx) { (void)m; wr(ea, cpu.x); }
OP(adc) { (void)m; add(rd(ea)); }
OP(sbc) { (void)m; add((byte)~rd(ea)); }
OP(and) { (void)m; cpu.a = nz(cpu.a & rd(ea)); }
OP(ora) { (void)m; cpu.a = nz(cpu.a | rd(ea)); }
OP(eor) { (void)m; cpu.a = nz(cpu.a ^ rd(ea)); }
OP(cmp) { (void)m; compare(cpu.a, rd(ea)); }
OP(cpx) { (void)m; compare(cpu.x, rd(ea)); }
OP(cpy) { (void)m; compare(cpu.y, rd(ea)); }
OP(inc) { (void)m; wr(ea, nz((byte)(rd(ea) + 1))); }
OP(dec) { (void)m; wr(ea, nz((byte)(rd(ea) - 1))); }

OP(lsr)
{
    byte v = shift_get(ea, m);
    flag(FLAG_C, v & 1);
    shift_put(ea, m, v >> 1);
}

OP(asl)
{
    byte v = shift_get(ea, m);
    flag(FLAG_C, v & 0x80);
    shift_put(ea, m, (byte)(v << 1));
}

OP(ror)
{
    byte v = shift_get(ea, m);
    byte in = (cpu.p & FLAG_C) ? 0x80 : 0;
    flag(FLAG_C, v & 1);
    shift_put(ea, m, (byte)(v >> 1 | in));
}

OP(inx) { UNUSED; nz(++cpu.x); }
OP(iny) { UNUSED; nz(++cpu.y); }
OP(dex) { UNUSED; nz(--cpu.x); }
OP(dey) { UNUSED; nz(--cpu.y); }
OP(tax) { UNUSED; cpu.x = nz(cpu.a); }
OP(txa) { UNUSED; cpu.a = nz(cpu.x); }
OP(tay) { UNUSED; cpu.y = nz(cpu.a); }
OP(clc) { UNUSED; flag(FLAG_C, 0); }
OP(sec) { UNUSED; flag(FLAG_C, 1); }
OP(pha) { UNUSED; push(cpu.a); }
OP(pla) { UNUSED; cpu.a = nz(pull()); }
OP(bne) { (void)m; branch(ea, !(cpu.p & FLAG_Z)); }
OP(beq) { (void)m; branch(ea, cpu.p & FLAG_Z); }
OP(bcc) { (void)m; branch(ea, !(cpu.p & FLAG_C)); }
OP(bcs) { (void)m; branch(ea, cpu.p & FLAG_C); }
OP(jmp) { (void)m; cpu.pc = ea; }

OP(jsr)
{
    word ret = (word)(cpu.pc - 1);
    (void)m;
    push((byte)(ret >> 8));
    push((byte)(ret & 0xFF));
    cpu.pc = ea;
}

OP(rts)
{
    byte lo = pull();
    byte hi = pull();
    UNUSED;
    cpu.pc = (word)((hi << 8 | lo) + 1);
}

OP(brk) { UNUSED; cpu.halted = 1; }

static const struct {
    op_fn *fn;
    enum mode mode;
    int cycles;
} optab[256] = {
    [0x00] = { op_brk, IMP, 7 }, [0x05] = { op_ora, ZP,  3 }, [0x06] = { op_asl, ZP,  5 },
    [0x09] = { op_ora, IMM, 2 }, [0x0A] = { op_asl, ACC, 2 }, [0x18] = { op_clc, IMP, 2 },
    [0x20] = { op_jsr, ABS, 6 }, [0x25] = { op_and, ZP,  3 }, [0x29] = { op_and, IMM, 2 },
    [0x38] = { op_sec, IMP, 2 }, [0x45] = { op_eor, ZP,  3 }, [0x46] = { op_lsr, ZP,  5 },
    [0x48] = { op_pha, IMP, 3 }, [0x49] = { op_eor, IMM, 2 }, [0x4A] = { op_lsr, ACC, 2 },
    [0x4C] = { op_jmp, ABS, 3 }, [0x60] = { op_rts, IMP, 6 }, [0x65] = { op_adc, ZP,  3 },
    [0x66] = { op_ror, ZP,  5 }, [0x68] = { op_pla, IMP, 4 }, [0x69] = { op_adc, IMM, 2 },
    [0x6A] = { op_ror, ACC, 2 }, [0x75] = { op_adc, ZPX, 4 }, [0x85] = { op_sta, ZP,  3 },
    [0x86] = { op_stx, ZP,  3 }, [0x88] = { op_dey, IMP, 2 }, [0x8A] = { op_txa, IMP, 2 },
    [0x8D] = { op_sta, ABS, 4 }, [0x90] = { op_bcc, REL, 2 }, [0x91] = { op_sta, IZY, 6 },
    [0x95] = { op_sta, ZPX, 4 }, [0x99] = { op_sta, ABY, 5 }, [0x9D] = { op_sta, ABX, 5 },
    [0xA0] = { op_ldy, IMM, 2 }, [0xA2] = { op_ldx, IMM, 2 }, [0xA5] = { op_lda, ZP,  3 },
    [0xA6] = { op_ldx, ZP,  3 }, [0xA8] = { op_tay, IMP, 2 }, [0xA9] = { op_lda, IMM, 2 },
    [0xAA] = { op_tax, IMP, 2 }, [0xAD] = { op_lda, ABS, 4 }, [0xB0] = { op_bcs, REL, 2 },
    [0xB1] = { op_lda, IZY, 5 }, [0xB5] = { op_lda, ZPX, 4 }, [0xB9] = { op_lda, ABY, 4 },
    [0xBD] = { op_lda, ABX, 4 }, [0xC0] = { op_cpy, IMM, 2 }, [0xC5] = { op_cmp, ZP,  3 },
    [0xC6] = { op_dec, ZP,  5 }, [0xC8] = { op_iny, IMP, 2 }, [0xC9] = { op_cmp, IMM, 2 },
    [0xCA] = { op_dex, IMP, 2 }, [0xD0] = { op_bne, REL, 2 }, [0xD5] = { op_cmp, ZPX, 4 },
    [0xE0] = { op_cpx, IMM, 2 }, [0xE5] = { op_sbc, ZP,  3 }, [0xE6] = { op_inc, ZP,  5 },
    [0xE8] = { op_inx, IMP, 2 }, [0xE9] = { op_sbc, IMM, 2 }, [0xF0] = { op_beq, REL, 2 },
};

static int run(word entry, unsigned long limit)
{
    cpu.pc = entry;
    cpu.sp = 0xFF;
    cpu.p = FLAG_U | FLAG_I;
    cpu.halted = 0;
    while (!cpu.halted) {
        byte opc = fetch();
        word ea;
        if (optab[opc].fn == NULL)
            return -opc;
        ea = address(optab[opc].mode);
        optab[opc].fn(ea, optab[opc].mode);
        cpu.cycles += (unsigned long)optab[opc].cycles;
        if (cpu.cycles > limit)
            return -1000;
    }
    return 0;
}

// --------------------------------------------------------------- test ROMs
// assembled by hand, so the listings are the real source

static const byte rom_sort[] = {        // org $0600
    0xA2, 0x00,             // 0600       LDX #0
    0xBD, 0x50, 0x06,       // 0602 copy: LDA data,X
    0x95, 0x10,             // 0605       STA $10,X
    0xE8,                   // 0607       INX
    0xE0, 0x08,             // 0608       CPX #8
    0xD0, 0xF6,             // 060A       BNE copy
    0xA0, 0x07,             // 060C       LDY #7
    0xA2, 0x00,             // 060E pass: LDX #0
    0xB5, 0x10,             // 0610 next: LDA $10,X
    0xD5, 0x11,             // 0612       CMP $11,X
    0x90, 0x08,             // 0614       BCC keep
    0x48,                   // 0616       PHA
    0xB5, 0x11,             // 0617       LDA $11,X
    0x95, 0x10,             // 0619       STA $10,X
    0x68,                   // 061B       PLA
    0x95, 0x11,             // 061C       STA $11,X
    0xE8,                   // 061E keep: INX
    0xE0, 0x07,             // 061F       CPX #7
    0xD0, 0xED,             // 0621       BNE next
    0x88,                   // 0623       DEY
    0xD0, 0xE8,             // 0624       BNE pass
    0x20, 0x30, 0x06,       // 0626       JSR sum
    0x00,                   // 0629       BRK
    0, 0, 0, 0, 0, 0,
    0xA9, 0x00,             // 0630 sum:  LDA #0
    0x85, 0x20,             // 0632       STA $20
    0x85, 0x21,             // 0634       STA $21
    0xAA,                   // 0636       TAX
    0x18,                   // 0637 more: CLC
    0xA5, 0x20,             // 0638       LDA $20
    0x75, 0x10,             // 063A       ADC $10,X
    0x85, 0x20,             // 063C       STA $20
    0x90, 0x02,             // 063E       BCC nocy
    0xE6, 0x21,             // 0640       INC $21
    0xE8,                   // 0642 nocy: INX
    0xE0, 0x08,             // 0643       CPX #8
    0xD0, 0xF0,             // 0645       BNE more
    0x60,                   // 0647       RTS
    0, 0, 0, 0, 0, 0, 0, 0,
    0xC8, 0x03, 0x7F, 0x80, 0x11, 0xFE, 0x42, 0x2A      // 0650 data
};

static const byte rom_mul[] = {         // org $0700, $32/$33 = $30 * $31
    0xA9, 0x00,             // 0700       LDA #0
    0xA2, 0x08,             // 0702       LDX #8
    0x46, 0x30,             // 0704 loop: LSR $30
    0x90, 0x03,             // 0706       BCC skip
    0x18,                   // 0708       CLC
    0x65, 0x31,             // 0709       ADC $31
    0x6A,                   // 070B skip: ROR A
    0x66, 0x32,             // 070C       ROR $32
    0xCA,                   // 070E       DEX
    0xD0, 0xF3,             // 070F       BNE loop
    0x85, 0x33,             // 0711       STA $33
    0x00                    // 0713       BRK
};

static const byte rom_hello[] = {       // org $0800
    0xA9, 0x10,             // 0800       LDA #<text
    0x85, 0x40,             // 0802       STA $40
    0xA9, 0x08,             // 0804       LDA #>text
    0x85, 0x41,             // 0806       STA $41
    0xA0, 0x00,             // 0808       LDY #0
    0xB1, 0x40,             // 080A loop: LDA ($40),Y
    0xF0, 0x0D,             // 080C       BEQ done
    0xD0, 0x05,             // 080E       BNE put
    'H', 'E', 'L', 'O', 0,  // 0810 text
    0x8D, 0x01, 0xF0,       // 0815 put:  STA $F001
    0xC8,                   // 0818       INY
    0xD0, 0xEF,             // 0819       BNE loop
    0x00                    // 081B done: BRK
};

static void load(word org, const byte *rom, size_t n)
{
    for (size_t i = 0; i < n; i++)
        ram[org + i] = rom[i];
}

int main(void)
{
    unsigned check;

    load(0x0600, rom_sort, sizeof rom_sort);
    load(0x0700, rom_mul, sizeof rom_mul);
    load(0x0800, rom_hello, sizeof rom_hello);

    if (run(0x0600, 10000) != 0) return 1;
    for (int i = 0x10; i < 0x17; i++)
        if (ram[i] > ram[i + 1]) return 2;
    check = ram[0x20] | ram[0x21] << 8;
    if (check != 0xC8 + 0x03 + 0x7F + 0x80 + 0x11 + 0xFE + 0x42 + 0x2A) return 3;

    ram[0x30] = 201;
    ram[0x31] = 173;
    if (run(0x0700, 20000) != 0) return 4;
    if ((ram[0x32] | ram[0x33] << 8) != 201 * 173) return 5;

    if (run(0x0800, 30000) != 0) return 6;
    if (console_len != 4 || console[0] != 'H' || console[3] != 'O') return 7;

    return (int)((cpu.cycles + check + cpu.p) & 0xFF);
}
