// Othello with bitboards: move generation by parallel prefix fills,
// negamax search with alpha-beta pruning and a transposition table.
#include <stdint.h>
#include <stdbool.h>

typedef uint64_t bb;

#define FILE_A 0x0101010101010101ULL
#define FILE_H 0x8080808080808080ULL
#define CORNERS 0x8100000000000081ULL
#define X_SQUARES 0x0042000000004200ULL

struct board { bb own, opp; };

enum { INF = 30000, WIN = 10000, TT_BITS = 12, TT_SIZE = 1 << TT_BITS };

struct tt_entry {
    bb own, opp;
    int16_t score;
    uint8_t depth, bound;       // bound: 0 empty, 1 exact, 2 lower, 3 upper
    uint8_t move;
};

static struct tt_entry table[TT_SIZE];
static uint32_t nodes, tt_hits;

static int popcount(bb x)
{
    x -= (x >> 1) & 0x5555555555555555ULL;
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return (int)((x * 0x0101010101010101ULL) >> 56);
}

static int first_square(bb x) { return popcount((x & (0 - x)) - 1); }

// One step in each of the eight directions, without wrap-around.
static bb shift(bb x, int dir)
{
    switch (dir) {
    case 0: return (x & ~FILE_H) << 1;
    case 1: return (x & ~FILE_A) >> 1;
    case 2: return x << 8;
    case 3: return x >> 8;
    case 4: return (x & ~FILE_H) << 9;
    case 5: return (x & ~FILE_A) >> 9;
    case 6: return (x & ~FILE_A) << 7;
    default: return (x & ~FILE_H) >> 7;
    }
}

static bb legal_moves(struct board b)
{
    const bb empty = ~(b.own | b.opp);
    bb moves = 0;
    for (int d = 0; d < 8; d++) {
        bb run = shift(b.own, d) & b.opp;
        for (int i = 0; i < 5; i++)
            run |= shift(run, d) & b.opp;
        moves |= shift(run, d) & empty;
    }
    return moves;
}

static bb flips(struct board b, int sq)
{
    const bb from = (bb)1 << sq;
    bb all = 0;
    for (int d = 0; d < 8; d++) {
        bb line = 0, cur = shift(from, d);
        while (cur & b.opp) {
            line |= cur;
            cur = shift(cur, d);
        }
        if (cur & b.own)
            all |= line;
    }
    return all;
}

// The side to move is always `own`.
static struct board play(struct board b, int sq)
{
    bb f = flips(b, sq);
    return (struct board){ b.opp & ~f, b.own | f | (bb)1 << sq };
}

static struct board pass(struct board b) { return (struct board){ b.opp, b.own }; }

static uint64_t perft(struct board b, int depth, bool passed)
{
    if (depth == 0)
        return 1;
    bb moves = legal_moves(b);
    if (!moves)
        return passed ? 1 : perft(pass(b), depth - 1, true);
    uint64_t n = 0;
    for (; moves; moves &= moves - 1)
        n += perft(play(b, first_square(moves)), depth - 1, false);
    return n;
}

static bb neighbours(bb x)
{
    bb n = 0;
    for (int d = 0; d < 8; d++)
        n |= shift(x, d);
    return n;
}

static int evaluate(struct board b)
{
    const bb empty = ~(b.own | b.opp);
    int mobility = popcount(legal_moves(b)) - popcount(legal_moves(pass(b)));
    int frontier = popcount(neighbours(empty) & b.opp) - popcount(neighbours(empty) & b.own);
    int corners = popcount(b.own & CORNERS) - popcount(b.opp & CORNERS);
    int risky = popcount(b.opp & X_SQUARES) - popcount(b.own & X_SQUARES);
    return 8 * mobility + 3 * frontier + 90 * corners + 25 * risky;
}

static int final_score(struct board b)
{
    int d = popcount(b.own) - popcount(b.opp);
    return d > 0 ? WIN + d : d < 0 ? -WIN + d : 0;
}

static struct tt_entry *probe(struct board b)
{
    uint64_t h = (b.own ^ (b.opp << 1 | b.opp >> 63)) * 0x9E3779B97F4A7C15ULL;
    return &table[h >> (64 - TT_BITS)];
}

static int negamax(struct board b, int depth, int alpha, int beta, bool passed, int *best_move)
{
    nodes++;
    if (depth == 0)
        return evaluate(b);

    bb moves = legal_moves(b);
    if (!moves) {
        if (passed)
            return final_score(b);
        return -negamax(pass(b), depth, -beta, -alpha, true, 0);
    }

    struct tt_entry *e = probe(b);
    int hint = -1;
    if (e->bound && e->own == b.own && e->opp == b.opp) {
        hint = e->move;
        if (e->depth >= depth && !best_move) {
            if (e->bound == 1 || (e->bound == 2 && e->score >= beta)
                || (e->bound == 3 && e->score <= alpha)) {
                tt_hits++;
                return e->score;
            }
        }
    }

    const int alpha0 = alpha;
    int best = -INF, best_sq = 0;
    // order: hash move, corners, the rest, squares next to a corner
    const bb first = hint >= 0 ? (bb)1 << hint : 0;
    const bb classes[4] = {
        first, CORNERS & ~first, ~(CORNERS | X_SQUARES | first), X_SQUARES & ~first
    };
    for (int c = 0; c < 4 && alpha < beta; c++) {
        for (bb m = moves & classes[c]; m; m &= m - 1) {
            int sq = first_square(m);
            int v = -negamax(play(b, sq), depth - 1, -beta, -alpha, false, 0);
            if (v > best) {
                best = v;
                best_sq = sq;
            }
            if (v > alpha)
                alpha = v;
            if (alpha >= beta)
                break;
        }
    }

    *e = (struct tt_entry){
        .own = b.own, .opp = b.opp, .score = (int16_t)best, .depth = (uint8_t)depth,
        .bound = best <= alpha0 ? 3 : best >= beta ? 2 : 1, .move = (uint8_t)best_sq
    };
    if (best_move)
        *best_move = best_sq;
    return best;
}

static int choose(struct board b, int max_depth, int *score)
{
    int move = -1;
    for (int d = 1; d <= max_depth; d++)
        *score = negamax(b, d, -INF, INF, false, &move);
    return move;
}

int main(void)
{
    // black (to move) on e4 and d5, white on d4 and e5
    const struct board start = { (bb)1 << 28 | (bb)1 << 35, (bb)1 << 27 | (bb)1 << 36 };
    static const uint32_t known[] = { 1, 4, 12, 56, 244, 1396, 8200 };

    for (int d = 0; d < 7; d++)
        if (perft(start, d, false) != known[d])
            return 1 + d;

    // self-play: depth 4 against depth 2, solved exactly near the end
    struct board b = start;
    uint32_t h = 0;
    int ply = 0, passes = 0;
    bool strong = true;
    while (passes < 2) {
        if (!legal_moves(b)) {
            b = pass(b);
            passes++;
        } else {
            int score = 0, empties = 64 - popcount(b.own | b.opp);
            int depth = empties <= 7 ? empties : strong ? 4 : 2;
            int sq = choose(b, depth, &score);
            b = play(b, sq);
            h = h * 67u + (uint32_t)sq;
            h = h * 67u + (uint32_t)(score + INF);
            passes = 0;
            ply++;
        }
        strong = !strong;
    }
    if ((b.own & b.opp) || popcount(b.own | b.opp) != ply + 4)
        return 10;

    int margin = popcount(b.own) - popcount(b.opp);     // from the view of the side to move
    h = h * 67u + (uint32_t)(margin + 64);
    h = h * 67u + nodes;
    h = h * 67u + tt_hits;
    return 11 + (int)((h ^ h >> 16) % 239u);
}
