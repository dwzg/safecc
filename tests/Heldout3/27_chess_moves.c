// Bitboard move generator for endgames without pawns, checked by perft.
// a1 = 0, h1 = 7, h8 = 63.
#include <stdint.h>
#include <stdbool.h>

typedef uint64_t BB;

enum Color { WHITE, BLACK };
enum Piece { KNIGHT, BISHOP, ROOK, QUEEN, KING, PIECE_NB, NO_PIECE = PIECE_NB };

typedef struct {
    BB pieces[2][PIECE_NB];
    BB occ[2];
    int side;
} Position;

typedef struct { uint8_t from, to, piece, captured; } Move;

static BB knightAtt[64], kingAtt[64];
static BB rays[8][64];      // N, E, NE, NW go up; S, W, SW, SE go down

#define BIT(s)     (UINT64_C(1) << (s))
#define SQ(f, r)   ((r) * 8 + (f))

static int popcount(BB b)
{
    int n = 0;
    for (; b; b &= b - 1) n++;
    return n;
}

// the bits below the lowest one, counted
static int lsb(BB b)
{
    return popcount((b & (~b + 1)) - 1);
}

static int msb(BB b)
{
    int n = 0;
    for (int s = 32; s; s >>= 1)
        if (b >> s) { b >>= s; n += s; }
    return n;
}

static int popLsb(BB *b)
{
    int s = lsb(*b);
    *b &= *b - 1;
    return s;
}

static void initTables(void)
{
    static const int dirs[8][2] = { {0,1}, {1,0}, {1,1}, {-1,1}, {0,-1}, {-1,0}, {-1,-1}, {1,-1} };
    static const int jumps[8][2] = { {1,2}, {2,1}, {2,-1}, {1,-2}, {-1,-2}, {-2,-1}, {-2,1}, {-1,2} };

    for (int s = 0; s < 64; s++) {
        int f = s % 8, r = s / 8;
        for (int d = 0; d < 8; d++) {
            int x = f + jumps[d][0], y = r + jumps[d][1];
            if (x >= 0 && x < 8 && y >= 0 && y < 8) knightAtt[s] |= BIT(SQ(x, y));
            x = f + dirs[d][0];
            y = r + dirs[d][1];
            if (x >= 0 && x < 8 && y >= 0 && y < 8) kingAtt[s] |= BIT(SQ(x, y));
            for (; x >= 0 && x < 8 && y >= 0 && y < 8; x += dirs[d][0], y += dirs[d][1])
                rays[d][s] |= BIT(SQ(x, y));
        }
    }
}

static inline BB rayAttack(int d, int s, BB occ)
{
    BB att = rays[d][s], blockers = att & occ;
    if (blockers) att ^= rays[d][d < 4 ? lsb(blockers) : msb(blockers)];
    return att;
}

static BB attacks(int piece, int s, BB occ)
{
    BB b = 0;
    switch (piece) {
    case KNIGHT: return knightAtt[s];
    case KING:   return kingAtt[s];
    case QUEEN:
    case ROOK:
        b = rayAttack(0, s, occ) | rayAttack(1, s, occ) | rayAttack(4, s, occ) | rayAttack(5, s, occ);
        if (piece == ROOK) return b;
        /* fall through */
    default:
        return b | rayAttack(2, s, occ) | rayAttack(3, s, occ) | rayAttack(6, s, occ) | rayAttack(7, s, occ);
    }
}

static bool attacked(const Position *p, int s, int by)
{
    BB occ = p->occ[WHITE] | p->occ[BLACK];
    for (int pc = KNIGHT; pc < PIECE_NB; pc++)
        if (attacks(pc, s, occ) & p->pieces[by][pc]) return true;
    return false;
}

static bool inCheck(const Position *p, int side)
{
    return attacked(p, lsb(p->pieces[side][KING]), !side);
}

static int generate(const Position *p, Move *list)
{
    int us = p->side, them = !us, n = 0;
    BB occ = p->occ[WHITE] | p->occ[BLACK];

    for (int pc = KNIGHT; pc < PIECE_NB; pc++)
        for (BB from = p->pieces[us][pc]; from;) {
            int f = popLsb(&from);
            for (BB to = attacks(pc, f, occ) & ~p->occ[us]; to;) {
                int t = popLsb(&to), cap = NO_PIECE;
                if (p->occ[them] & BIT(t))
                    for (cap = KNIGHT; !(p->pieces[them][cap] & BIT(t)); cap++) {}
                list[n++] = (Move){ (uint8_t)f, (uint8_t)t, (uint8_t)pc, (uint8_t)cap };
            }
        }
    return n;
}

static Position makeMove(Position p, Move m)
{
    BB change = BIT(m.from) | BIT(m.to);
    p.pieces[p.side][m.piece] ^= change;
    p.occ[p.side] ^= change;
    p.side = !p.side;
    if (m.captured != NO_PIECE) {
        p.pieces[p.side][m.captured] ^= BIT(m.to);
        p.occ[p.side] ^= BIT(m.to);
    }
    return p;
}

typedef struct { uint64_t nodes, captures, checks, mates; } Perft;

static void perft(const Position *p, int depth, Perft *res)
{
    Move list[218];
    int n = generate(p, list);

    for (int i = 0; i < n; i++) {
        Position q = makeMove(*p, list[i]);
        if (inCheck(&q, p->side)) continue;
        if (depth > 1) {
            perft(&q, depth - 1, res);
        } else {
            res->nodes++;
            res->captures += list[i].captured != NO_PIECE;
            if (inCheck(&q, q.side)) {
                Move reply[218];
                int k, m = generate(&q, reply);
                res->checks++;
                for (k = 0; k < m; k++) {
                    Position r = makeMove(q, reply[k]);
                    if (!inCheck(&r, q.side)) break;
                }
                res->mates += k == m;
            }
        }
    }
}

static bool parse(Position *p, const char *fen)
{
    static const char names[] = "NBRQKnbrqk";
    int f = 0, r = 7;

    *p = (Position){ 0 };
    for (; *fen && *fen != ' '; fen++) {
        if (*fen == '/') { f = 0; r--; continue; }
        if (*fen >= '1' && *fen <= '8') { f += *fen - '0'; continue; }
        int k = 0;
        while (names[k] && names[k] != *fen) k++;
        if (k == 10 || f > 7 || r < 0) return false;
        p->pieces[k / 5][k % 5] |= BIT(SQ(f, r));
        p->occ[k / 5] |= BIT(SQ(f, r));
        f++;
    }
    p->side = fen[0] && fen[1] == 'b' ? BLACK : WHITE;
    return popcount(p->pieces[WHITE][KING]) == 1 && popcount(p->pieces[BLACK][KING]) == 1;
}

int main(void)
{
    static const struct { const char *fen; int depth; } suite[] = {
        { "r3k2r/8/8/8/8/8/8/R3K2R w", 3 },
        { "8/2k5/8/3n4/8/2B5/4K3/7Q w", 3 },
        { "6k1/8/6K1/8/8/8/8/R7 w", 2 },
        { "4k3/1b6/8/3q4/4N3/8/3RK3/8 w", 3 },
    };
    Perft total = { 0 };
    Position p;

    initTables();
    for (unsigned i = 0; i < sizeof suite / sizeof suite[0]; i++) {
        if (!parse(&p, suite[i].fen)) return 1;
        perft(&p, suite[i].depth, &total);
    }
    return (int)((total.nodes + total.captures * 3 + total.checks * 5 + total.mates * 7) % 256);
}
