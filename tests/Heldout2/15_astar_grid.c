#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

/* A* over a terrain grid. Eight-way movement; costs are in tenths, so a
 * straight step on open ground is 10 and a diagonal one 14. */

#define W 32
#define H 16
#define CELLS (W * H)

static const char *const world[H] = {
    "S...#...........~~~~............",
    ".##.#.#########.~~~~.######.###.",
    ".#..#.#.......#.~~~~.#....#.#...",
    ".#.##.#.#####.#.~~~~.#.##.#.#.##",
    ".#....#.#...#.#...^^.#.##...#...",
    ".######.#.#.#.###.^^.#.######.#.",
    "........#.#.#...#.^^.#........#.",
    "#########.#.###.#.^^.##########.",
    "..........#...#.#.^^......^^^^..",
    ".############.#.#.###.###.^^^^..",
    ".#..........#.#.#...#.#...^^^^..",
    ".#.########.#.#.###.#.#.########",
    ".#.#......#.#.#...#.#.#.....~~..",
    ".#.#.####.#.#.###.#.#.#####.~~#.",
    ".#...#....#.......#.#.......~~#.",
    ".#####.############.########~~.G",
};

typedef uint16_t cell_t;
#define NONE UINT16_MAX

typedef struct {
    cell_t   heap[CELLS];
    uint16_t where[CELLS];      /* heap index + 1; 0 when not queued */
    int      n;
    uint32_t key[CELLS];
} pqueue;

typedef struct {
    uint32_t g[CELLS];
    cell_t   from[CELLS];
    bool     closed[CELLS];
    pqueue   open;
    int      expanded;
} search;

typedef uint32_t (*heuristic_fn)(int x0, int y0, int x1, int y1);

static int terrain_cost(char c)
{
    switch (c) {
    case '#': return 0;                 /* wall */
    case '~': return 4;                 /* water */
    case '^': return 3;                 /* hills */
    default:  return 1;
    }
}

/* Ties are broken by the cell number so that the order is well defined. */
static bool before(const pqueue *q, cell_t a, cell_t b)
{
    return q->key[a] != q->key[b] ? q->key[a] < q->key[b] : a < b;
}

static void place(pqueue *q, int i, cell_t c)
{
    q->heap[i] = c;
    q->where[c] = (uint16_t)(i + 1);
}

static void sift_up(pqueue *q, int i)
{
    cell_t c = q->heap[i];
    while (i > 0 && before(q, c, q->heap[(i - 1) / 2])) {
        place(q, i, q->heap[(i - 1) / 2]);
        i = (i - 1) / 2;
    }
    place(q, i, c);
}

static void sift_down(pqueue *q, int i)
{
    cell_t c = q->heap[i];
    for (int kid; (kid = 2 * i + 1) < q->n; i = kid) {
        if (kid + 1 < q->n && before(q, q->heap[kid + 1], q->heap[kid]))
            kid++;
        if (!before(q, q->heap[kid], c))
            break;
        place(q, i, q->heap[kid]);
    }
    place(q, i, c);
}

static void pq_put(pqueue *q, cell_t c, uint32_t key)
{
    q->key[c] = key;                    /* keys only ever decrease */
    if (q->where[c] == 0)
        place(q, q->n++, c);
    sift_up(q, q->where[c] - 1);
}

static cell_t pq_take(pqueue *q)
{
    cell_t top = q->heap[0], last = q->heap[--q->n];
    q->where[top] = 0;
    if (q->n > 0) {
        place(q, 0, last);
        sift_down(q, 0);
    }
    return top;
}

static uint32_t octile(int x0, int y0, int x1, int y1)
{
    int dx = x0 < x1 ? x1 - x0 : x0 - x1;
    int dy = y0 < y1 ? y1 - y0 : y0 - y1;
    return (uint32_t)(dx > dy ? 10 * dx + 4 * dy : 10 * dy + 4 * dx);
}

static uint32_t zero(int x0, int y0, int x1, int y1)
{
    (void)x0, (void)y0, (void)x1, (void)y1;
    return 0;
}

static cell_t find(char what)
{
    for (int i = 0; i < CELLS; i++)
        if (world[i / W][i % W] == what)
            return (cell_t)i;
    return NONE;
}

static bool passable(int x, int y)
{
    return x >= 0 && x < W && y >= 0 && y < H && terrain_cost(world[y][x]) != 0;
}

static bool find_path(search *s, cell_t start, cell_t goal, heuristic_fn h)
{
    static const int8_t dir[8][2] = {
        { 1, 0 }, { 0, 1 }, { -1, 0 }, { 0, -1 }, { 1, 1 }, { -1, 1 }, { -1, -1 }, { 1, -1 }
    };
    const int gx = goal % W, gy = goal / W;

    *s = (search){ 0 };
    for (int i = 0; i < CELLS; i++) {
        s->g[i] = UINT32_MAX;
        s->from[i] = NONE;
    }
    s->g[start] = 0;
    pq_put(&s->open, start, h(start % W, start / W, gx, gy));

    while (s->open.n > 0) {
        cell_t c = pq_take(&s->open);
        if (c == goal)
            return true;
        s->closed[c] = true;
        s->expanded++;

        const int x = c % W, y = c / W;
        for (int d = 0; d < 8; d++) {
            const int nx = x + dir[d][0], ny = y + dir[d][1];
            if (!passable(nx, ny))
                continue;
            /* no cutting of corners */
            if (d >= 4 && (!passable(nx, y) || !passable(x, ny)))
                continue;
            const cell_t to = (cell_t)(ny * W + nx);
            if (s->closed[to])
                continue;
            const uint32_t step = (d < 4 ? 10u : 14u) * (uint32_t)terrain_cost(world[ny][nx]);
            const uint32_t g = s->g[c] + step;
            if (g < s->g[to]) {
                s->g[to] = g;
                s->from[to] = c;
                pq_put(&s->open, to, g + h(nx, ny, gx, gy));
            }
        }
    }
    return false;
}

/* Walk back from the goal, re-adding the costs. */
static bool verify(const search *s, cell_t start, cell_t goal, uint32_t *hash, int *length)
{
    uint32_t sum = 0;
    *length = 0;
    for (cell_t c = goal; c != start; c = s->from[c]) {
        const cell_t p = s->from[c];
        if (p == NONE || *length > CELLS)
            return false;
        const int dx = c % W - p % W, dy = c / W - p / W;
        if (dx < -1 || dx > 1 || dy < -1 || dy > 1)
            return false;
        sum += (dx && dy ? 14u : 10u) * (uint32_t)terrain_cost(world[c / W][c % W]);
        *hash = *hash * 37u + c;
        ++*length;
    }
    return sum == s->g[goal];
}

int main(void)
{
    static search astar, dijkstra;
    const cell_t start = find('S'), goal = find('G');
    uint32_t hash = 0;
    int len_a, len_d;

    if (start == NONE || goal == NONE)
        return 1;
    if (!find_path(&astar, start, goal, octile))
        return 2;
    if (!find_path(&dijkstra, start, goal, zero))
        return 3;
    if (astar.g[goal] != dijkstra.g[goal])
        return 4;
    if (astar.expanded > dijkstra.expanded)
        return 5;
    if (!verify(&astar, start, goal, &hash, &len_a) || !verify(&dijkstra, start, goal, &hash, &len_d))
        return 6;

    /* a sealed-off target: every reachable cell must have been expanded */
    const cell_t pocket = 3 * W + 23;           /* wall cell, never enqueued */
    static search all;
    if (find_path(&all, start, pocket, octile))
        return 7;

    hash = hash * 37u + astar.g[goal];
    hash = hash * 37u + (uint32_t)(len_a * 100 + len_d);
    hash = hash * 37u + (uint32_t)(astar.expanded + 3 * dijkstra.expanded + 5 * all.expanded);
    for (int i = 0; i < CELLS; i++)
        if (all.closed[i])
            hash = hash * 5u + all.g[i];
    return 8 + (int)(hash % 242u);
}
