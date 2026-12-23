/* 6502 core (documented instructions except decimal mode), run on a few
 * small machine-code programs. */
#include <stdint.h>
#include <stdbool.h>

typedef uint8_t u8;
typedef uint16_t u16;

enum { C = 0x01, Z = 0x02, I = 0x04, D = 0x08, B = 0x10, U = 0x20, V = 0x40, N = 0x80 };

struct cpu {
    u8 a, x, y, sp, p;
    u16 pc;
    uint32_t cycles;
    bool halted;
    u8 *mem;            /* 64 KiB */
};

enum mode { IMP, ACC, IMM, ZPG, ZPX, ZPY, ABS, ABX, ABY, IND, IZX, IZY, REL };
enum mnemonic {
    XXX, ADC, AND, ASL, BCC, BCS, BEQ, BIT, BMI, BNE, BPL, BRK, BVC, BVS, CLC, CLD, CLI, CLV, CMP,
    CPX, CPY, DEC, DEX, DEY, EOR, INC, INX, INY, JMP, JSR, LDA, LDX, LDY, LSR, NOP, ORA, PHA, PHP,
    PLA, PLP, ROL, ROR, RTI, RTS, SBC, SEC, SED, SEI, STA, STX, STY, TAX, TAY, TSX, TXA, TXS, TYA
};

struct opinfo { u8 op, mode, cycles; };

#define ILL { XXX, IMP, 2 }
static const struct opinfo ops[256] = {
/* 0 */ {BRK,IMP,7},{ORA,IZX,6},ILL,ILL,ILL,{ORA,ZPG,3},{ASL,ZPG,5},ILL,{PHP,IMP,3},{ORA,IMM,2},{ASL,ACC,2},ILL,ILL,{ORA,ABS,4},{ASL,ABS,6},ILL,
/* 1 */ {BPL,REL,2},{ORA,IZY,5},ILL,ILL,ILL,{ORA,ZPX,4},{ASL,ZPX,6},ILL,{CLC,IMP,2},{ORA,ABY,4},ILL,ILL,ILL,{ORA,ABX,4},{ASL,ABX,7},ILL,
/* 2 */ {JSR,ABS,6},{AND,IZX,6},ILL,ILL,{BIT,ZPG,3},{AND,ZPG,3},{ROL,ZPG,5},ILL,{PLP,IMP,4},{AND,IMM,2},{ROL,ACC,2},ILL,{BIT,ABS,4},{AND,ABS,4},{ROL,ABS,6},ILL,
/* 3 */ {BMI,REL,2},{AND,IZY,5},ILL,ILL,ILL,{AND,ZPX,4},{ROL,ZPX,6},ILL,{SEC,IMP,2},{AND,ABY,4},ILL,ILL,ILL,{AND,ABX,4},{ROL,ABX,7},ILL,
/* 4 */ {RTI,IMP,6},{EOR,IZX,6},ILL,ILL,ILL,{EOR,ZPG,3},{LSR,ZPG,5},ILL,{PHA,IMP,3},{EOR,IMM,2},{LSR,ACC,2},ILL,{JMP,ABS,3},{EOR,ABS,4},{LSR,ABS,6},ILL,
/* 5 */ {BVC,REL,2},{EOR,IZY,5},ILL,ILL,ILL,{EOR,ZPX,4},{LSR,ZPX,6},ILL,{CLI,IMP,2},{EOR,ABY,4},ILL,ILL,ILL,{EOR,ABX,4},{LSR,ABX,7},ILL,
/* 6 */ {RTS,IMP,6},{ADC,IZX,6},ILL,ILL,ILL,{ADC,ZPG,3},{ROR,ZPG,5},ILL,{PLA,IMP,4},{ADC,IMM,2},{ROR,ACC,2},ILL,{JMP,IND,5},{ADC,ABS,4},{ROR,ABS,6},ILL,
/* 7 */ {BVS,REL,2},{ADC,IZY,5},ILL,ILL,ILL,{ADC,ZPX,4},{ROR,ZPX,6},ILL,{SEI,IMP,2},{ADC,ABY,4},ILL,ILL,ILL,{ADC,ABX,4},{ROR,ABX,7},ILL,
/* 8 */ ILL,{STA,IZX,6},ILL,ILL,{STY,ZPG,3},{STA,ZPG,3},{STX,ZPG,3},ILL,{DEY,IMP,2},ILL,{TXA,IMP,2},ILL,{STY,ABS,4},{STA,ABS,4},{STX,ABS,4},ILL,
/* 9 */ {BCC,REL,2},{STA,IZY,6},ILL,ILL,{STY,ZPX,4},{STA,ZPX,4},{STX,ZPY,4},ILL,{TYA,IMP,2},{STA,ABY,5},{TXS,IMP,2},ILL,ILL,{STA,ABX,5},ILL,ILL,
/* A */ {LDY,IMM,2},{LDA,IZX,6},{LDX,IMM,2},ILL,{LDY,ZPG,3},{LDA,ZPG,3},{LDX,ZPG,3},ILL,{TAY,IMP,2},{LDA,IMM,2},{TAX,IMP,2},ILL,{LDY,ABS,4},{LDA,ABS,4},{LDX,ABS,4},ILL,
/* B */ {BCS,REL,2},{LDA,IZY,5},ILL,ILL,{LDY,ZPX,4},{LDA,ZPX,4},{LDX,ZPY,4},ILL,{CLV,IMP,2},{LDA,ABY,4},{TSX,IMP,2},ILL,{LDY,ABX,4},{LDA,ABX,4},{LDX,ABY,4},ILL,
/* C */ {CPY,IMM,2},{CMP,IZX,6},ILL,ILL,{CPY,ZPG,3},{CMP,ZPG,3},{DEC,ZPG,5},ILL,{INY,IMP,2},{CMP,IMM,2},{DEX,IMP,2},ILL,{CPY,ABS,4},{CMP,ABS,4},{DEC,ABS,6},ILL,
/* D */ {BNE,REL,2},{CMP,IZY,5},ILL,ILL,ILL,{CMP,ZPX,4},{DEC,ZPX,6},ILL,{CLD,IMP,2},{CMP,ABY,4},ILL,ILL,ILL,{CMP,ABX,4},{DEC,ABX,7},ILL,
/* E */ {CPX,IMM,2},{SBC,IZX,6},ILL,ILL,{CPX,ZPG,3},{SBC,ZPG,3},{INC,ZPG,5},ILL,{INX,IMP,2},{SBC,IMM,2},{NOP,IMP,2},ILL,{CPX,ABS,4},{SBC,ABS,4},{INC,ABS,6},ILL,
/* F */ {BEQ,REL,2},{SBC,IZY,5},ILL,ILL,ILL,{SBC,ZPX,4},{INC,ZPX,6},ILL,{SED,IMP,2},{SBC,ABY,4},ILL,ILL,ILL,{SBC,ABX,4},{INC,ABX,7},ILL,
};
#undef ILL

static u8 rd(const struct cpu *c, u16 a) { return c->mem[a]; }
static void wr(struct cpu *c, u16 a, u8 v) { c->mem[a] = v; }
static u16 rd16(const struct cpu *c, u16 a) { return (u16)(rd(c, a) | rd(c, (u16)(a + 1)) << 8); }
/* the zero page wraps, and so does the famous JMP ($xxFF) */
static u16 rd16wrap(const struct cpu *c, u16 a)
{
    return (u16)(rd(c, a) | rd(c, (u16)((a & 0xFF00) | ((a + 1) & 0xFF))) << 8);
}
static u8 fetch(struct cpu *c) { return rd(c, c->pc++); }
static void push(struct cpu *c, u8 v) { wr(c, (u16)(0x100 | c->sp--), v); }
static u8 pull(struct cpu *c) { return rd(c, (u16)(0x100 | ++c->sp)); }

static void flag(struct cpu *c, u8 f, bool on) { c->p = (u8)(on ? c->p | f : c->p & ~f); }
static u8 nz(struct cpu *c, u8 v)
{
    flag(c, Z, v == 0);
    flag(c, N, v & 0x80);
    return v;
}

static u16 indexed(struct cpu *c, u16 base, u8 i, bool store)
{
    u16 a = (u16)(base + i);
    if (!store && (a ^ base) & 0xFF00)
        c->cycles++;                    /* page crossed */
    return a;
}

static u16 address(struct cpu *c, enum mode m, bool store)
{
    u16 a;
    switch (m) {
    case IMM: return c->pc++;
    case ZPG: return fetch(c);
    case ZPX: return (u8)(fetch(c) + c->x);
    case ZPY: return (u8)(fetch(c) + c->y);
    case IZX: return rd16wrap(c, (u8)(fetch(c) + c->x));
    case IZY: return indexed(c, rd16wrap(c, fetch(c)), c->y, store);
    case REL:
        a = fetch(c);
        return (u16)(c->pc + a - (a & 0x80 ? 0x100 : 0));
    case ABS: case ABX: case ABY: case IND:
        a = rd16(c, c->pc);
        c->pc = (u16)(c->pc + 2);
        return m == ABX ? indexed(c, a, c->x, store) : m == ABY ? indexed(c, a, c->y, store)
             : m == IND ? rd16wrap(c, a) : a;
    default:  return 0;
    }
}

static void add(struct cpu *c, u8 m)
{
    unsigned r = (unsigned)c->a + m + (c->p & C);
    flag(c, C, r > 0xFF);
    flag(c, V, ~(c->a ^ m) & (c->a ^ r) & 0x80);
    c->a = nz(c, (u8)r);
}

static void compare(struct cpu *c, u8 r, u8 m)
{
    flag(c, C, r >= m);
    nz(c, (u8)(r - m));
}

static void branch(struct cpu *c, u16 to, bool taken)
{
    if (!taken)
        return;
    c->cycles += 1 + (((c->pc ^ to) & 0xFF00) != 0);
    c->pc = to;
}

static u8 shift(struct cpu *c, enum mnemonic op, u8 v)
{
    u8 in = c->p & C;
    bool left = op == ASL || op == ROL;
    flag(c, C, v & (left ? 0x80 : 0x01));
    if (left)
        return nz(c, (u8)(v << 1 | (op == ROL ? in : 0)));
    return nz(c, (u8)(v >> 1 | (op == ROR ? in << 7 : 0)));
}

static void step(struct cpu *c)
{
    const struct opinfo *o = &ops[fetch(c)];
    enum mnemonic op = (enum mnemonic)o->op;
    u16 ea = address(c, (enum mode)o->mode, op == STA || o->cycles == 7);

    c->cycles += o->cycles;
    switch (op) {
    case LDA: c->a = nz(c, rd(c, ea)); break;
    case LDX: c->x = nz(c, rd(c, ea)); break;
    case LDY: c->y = nz(c, rd(c, ea)); break;
    case STA: wr(c, ea, c->a); break;
    case STX: wr(c, ea, c->x); break;
    case STY: wr(c, ea, c->y); break;
    case TAX: c->x = nz(c, c->a); break;
    case TAY: c->y = nz(c, c->a); break;
    case TXA: c->a = nz(c, c->x); break;
    case TYA: c->a = nz(c, c->y); break;
    case TSX: c->x = nz(c, c->sp); break;
    case TXS: c->sp = c->x; break;
    case ORA: c->a = nz(c, c->a | rd(c, ea)); break;
    case AND: c->a = nz(c, c->a & rd(c, ea)); break;
    case EOR: c->a = nz(c, c->a ^ rd(c, ea)); break;
    case ADC: add(c, rd(c, ea)); break;
    case SBC: add(c, (u8)~rd(c, ea)); break;
    case CMP: compare(c, c->a, rd(c, ea)); break;
    case CPX: compare(c, c->x, rd(c, ea)); break;
    case CPY: compare(c, c->y, rd(c, ea)); break;
    case BIT:
        flag(c, Z, (c->a & rd(c, ea)) == 0);
        c->p = (u8)((c->p & 0x3F) | (rd(c, ea) & 0xC0));
        break;
    case INC: wr(c, ea, nz(c, (u8)(rd(c, ea) + 1))); break;
    case DEC: wr(c, ea, nz(c, (u8)(rd(c, ea) - 1))); break;
    case INX: c->x = nz(c, (u8)(c->x + 1)); break;
    case INY: c->y = nz(c, (u8)(c->y + 1)); break;
    case DEX: c->x = nz(c, (u8)(c->x - 1)); break;
    case DEY: c->y = nz(c, (u8)(c->y - 1)); break;
    case ASL: case LSR: case ROL: case ROR:
        if (o->mode == ACC)
            c->a = shift(c, op, c->a);
        else
            wr(c, ea, shift(c, op, rd(c, ea)));
        break;
    case BCC: branch(c, ea, !(c->p & C)); break;
    case BCS: branch(c, ea, c->p & C); break;
    case BNE: branch(c, ea, !(c->p & Z)); break;
    case BEQ: branch(c, ea, c->p & Z); break;
    case BPL: branch(c, ea, !(c->p & N)); break;
    case BMI: branch(c, ea, c->p & N); break;
    case BVC: branch(c, ea, !(c->p & V)); break;
    case BVS: branch(c, ea, c->p & V); break;
    case CLC: flag(c, C, false); break;
    case SEC: flag(c, C, true); break;
    case CLI: flag(c, I, false); break;
    case SEI: flag(c, I, true); break;
    case CLD: flag(c, D, false); break;
    case SED: flag(c, D, true); break;
    case CLV: flag(c, V, false); break;
    case PHA: push(c, c->a); break;
    case PHP: push(c, c->p | B | U); break;
    case PLA: c->a = nz(c, pull(c)); break;
    case PLP: c->p = (u8)((pull(c) & ~B) | U); break;
    case JMP: c->pc = ea; break;
    case JSR:
        c->pc--;
        push(c, (u8)(c->pc >> 8));
        push(c, (u8)c->pc);
        c->pc = ea;
        break;
    case RTS:
        c->pc = pull(c);
        c->pc = (u16)((c->pc | pull(c) << 8) + 1);
        break;
    case RTI:
        c->p = (u8)((pull(c) & ~B) | U);
        c->pc = pull(c);
        c->pc = (u16)(c->pc | pull(c) << 8);
        break;
    case NOP: break;
    case BRK: case XXX: c->halted = true; break;    /* used as "exit" here */
    }
}

static uint32_t run(struct cpu *c, const u8 *code, int len, uint32_t limit)
{
    static u8 memory[0x10000];
    for (uint32_t i = 0; i < sizeof memory; i++)
        memory[i] = 0;
    for (int i = 0; i < len; i++)
        memory[0x0600 + i] = code[i];
    *c = (struct cpu){ .sp = 0xFD, .p = U | I, .pc = 0x0600, .mem = memory };
    while (!c->halted && c->cycles < limit)
        step(c);
    return c->cycles;
}

/* sieve of Eratosthenes over $0200-$02FF; the count of primes ends in $10 */
static const u8 sieve[] = {
    0xA2, 0x02,             /*       LDX #2          */
    0xBD, 0x00, 0x02,       /* next  LDA $0200,X     */
    0xD0, 0x13,             /*       BNE skip        */
    0xE6, 0x10,             /*       INC $10         */
    0x86, 0x11,             /*       STX $11         */
    0x8A,                   /*       TXA             */
    0x18,                   /* mark  CLC             */
    0x65, 0x11,             /*       ADC $11         */
    0xB0, 0x09,             /*       BCS skip        */
    0xA8,                   /*       TAY             */
    0xA9, 0x01,             /*       LDA #1          */
    0x99, 0x00, 0x02,       /*       STA $0200,Y     */
    0x98,                   /*       TYA             */
    0xD0, 0xF2,             /*       BNE mark        */
    0xE8,                   /* skip  INX             */
    0xD0, 0xE5,             /*       BNE next        */
    0x00
};

/* 16-bit product of $20 and $21 by shift and add, through a subroutine */
static const u8 multiply[] = {
    0xA9, 0xC7, 0x85, 0x20, /*       LDA #199 STA $20 */
    0xA9, 0xE9, 0x85, 0x21, /*       LDA #233 STA $21 */
    0x20, 0x0C, 0x06, 0x00, /*       JSR mul  BRK     */
    0xA9, 0x00, 0xA2, 0x08, /* mul   LDA #0  LDX #8   */
    0x46, 0x20,             /* loop  LSR $20          */
    0x90, 0x03,             /*       BCC none         */
    0x18, 0x65, 0x21,       /*       CLC ADC $21      */
    0x6A, 0x66, 0x22,       /* none  ROR A ROR $22    */
    0xCA, 0xD0, 0xF3,       /*       DEX BNE loop     */
    0x85, 0x23, 0x60        /*       STA $23 RTS      */
};

/* flags on the stack after each of 0x50+0x50, 0xD0-0x30-1, a compare; JMP () */
static const u8 flags[] = {
    0xD8, 0x18, 0xA9, 0x50, 0x69, 0x50, 0x08,           /* CLD CLC LDA# ADC# PHP */
    0x18, 0xA9, 0xD0, 0xE9, 0x30, 0x08, 0x48,           /* CLC LDA# SBC# PHP PHA */
    0xC9, 0xA0, 0x08, 0x24, 0x40, 0x08,                 /* CMP# PHP BIT PHP */
    0xA9, 0x1F, 0x8D, 0xFF, 0x03, 0xA9, 0x06, 0x8D, 0x00, 0x03, /* vector at $03FF/$0300 */
    0xEA, 0x6C, 0xFF, 0x03                              /* NOP JMP ($03FF) */
};

int main(void)
{
    struct cpu c;
    uint32_t h = 2166136261u, cyc;
    int i;

    cyc = run(&c, sieve, sizeof sieve, 100000);
    if (!c.halted || c.mem[0x10] != 54)
        return 1;
    h = (h ^ cyc) * 16777619u;
    cyc = run(&c, multiply, sizeof multiply, 1000);
    if ((c.mem[0x23] << 8 | c.mem[0x22]) != 199 * 233 || c.sp != 0xFD)
        return 2;
    h = (h ^ cyc) * 16777619u;
    cyc = run(&c, flags, sizeof flags, 200);
    if (cyc < 200 || c.mem[0x1FD] != (N | V | U | B | I) || c.mem[0x1FC] != (N | C | U | B | I))
        return 3;                       /* the last program loops on purpose */
    for (i = 0x1F0; i < 0x200; i++)
        h = (h ^ c.mem[i]) * 16777619u;
    h = (h ^ c.pc ^ (uint32_t)c.p << 16) * 16777619u;
    return 4 + (int)((h ^ h >> 16) % 246u);
}
