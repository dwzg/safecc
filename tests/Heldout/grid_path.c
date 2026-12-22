/* Dijkstra's shortest path over a weighted ASCII map.  '#' is a wall, digits
 * are the cost of entering a cell, '.' costs one.  The frontier is a binary
 * heap with decrease-key through a position index.  The path is traced back
 * and drawn on a copy of the map. */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>

#define ROWS 11
#define COLS 24
#define CELLS (ROWS * COLS)

static const char map[ROWS][COLS + 1] = {
    "S...#......9.....#.....",
    ".##.#.####.9.###.#.###.",
    ".#..#.#..#.9.#...#...#.",
    ".#.##.#.##.9.#.#####.#.",
    ".#....#....9.#.....#.#.",
    ".######.####.#####.#.#.",
    "......#.#....5555#.#.#.",
    "#####.#.#.##.####..#.#.",
    "#...#...#..#......##.#.",
    "#.#.#####.####.##....#.",
    "..#......5.....#..####E",
};

static int dist[CELLS], from[CELLS];
static int heap[CELLS], where[CELLS], heap_len;    /* where: index in heap or -1 */

static int width(void)
{
    int w = 0;
    while (map[0][w])
        w++;
    return w;
}

static int cost(int cell)
{
    char c = map[cell / COLS][cell % COLS];

    if (c == '#' || c == '\0')
        return -1;
    return c >= '0' && c <= '9' ? c - '0' : 1;
}

static void place(int i, int cell)
{
    heap[i] = cell;
    where[cell] = i;
}

static void up(int i)
{
    int cell = heap[i];
    while (i > 0 && dist[heap[(i - 1) / 2]] > dist[cell]) {
        place(i, heap[(i - 1) / 2]);
        i = (i - 1) / 2;
    }
    place(i, cell);
}

static void down(int i)
{
    int cell = heap[i];
    for (;;) {
        int c = 2 * i + 1;
        if (c >= heap_len)
            break;
        if (c + 1 < heap_len && dist[heap[c + 1]] < dist[heap[c]])
            c++;
        if (dist[heap[c]] >= dist[cell])
            break;
        place(i, heap[c]);
        i = c;
    }
    place(i, cell);
}

static int pop(void)
{
    int top = heap[0];
    where[top] = -1;
    if (--heap_len > 0) {
        heap[0] = heap[heap_len];
        down(0);
    }
    return top;
}

static void relax(int cell, int d, int via)
{
    if (d >= dist[cell])
        return;
    dist[cell] = d;
    from[cell] = via;
    if (where[cell] < 0)
        place(heap_len++, cell);
    up(where[cell]);
}

/* Fills dist[] and from[]; returns the number of cells settled. */
static int dijkstra(int start)
{
    static const int dr[] = { -1, 0, 1, 0 }, dc[] = { 0, 1, 0, -1 };
    int settled = 0;

    for (int i = 0; i < CELLS; i++) {
        dist[i] = INT_MAX;
        from[i] = where[i] = -1;
    }
    heap_len = 0;
    relax(start, 0, -1);
    while (heap_len) {
        int u = pop();
        settled++;
        for (int k = 0; k < 4; k++) {
            int r = u / COLS + dr[k], c = u % COLS + dc[k];
            if (r < 0 || r >= ROWS || c < 0 || c >= COLS)
                continue;
            int v = r * COLS + c, w = cost(v);
            if (w >= 0)
                relax(v, dist[u] + w, u);
        }
    }
    return settled;
}

static int find(char what)
{
    for (int r = 0; r < ROWS; r++)
        for (int c = 0; map[r][c]; c++)
            if (map[r][c] == what)
                return r * COLS + c;
    return -1;
}

/* No edge may offer a shorter way: certifies all distances at once. */
static bool certify(int start)
{
    for (int u = 0; u < CELLS; u++) {
        int w = cost(u);
        if (w < 0 || u == start)
            continue;
        int best = INT_MAX;
        const int nb[4] = { u - COLS, u + COLS, u % COLS ? u - 1 : -1, u % COLS < COLS - 1 ? u + 1 : -1 };
        for (int k = 0; k < 4; k++)
            if (nb[k] >= 0 && nb[k] < CELLS && dist[nb[k]] < best)
                best = dist[nb[k]];
        if (best == INT_MAX ? dist[u] != INT_MAX : dist[u] != best + w)
            return false;
    }
    return dist[start] == 0;
}

int main(void)
{
    char drawn[ROWS][COLS + 1];
    int start = find('S'), end = find('E');
    int open = 0, settled, total, back, steps = 0;

    if (width() != COLS - 1 || start != 0 || end < 0)
        return 1;
    for (int i = 0; i < CELLS; i++)
        open += cost(i) >= 0;

    settled = dijkstra(start);
    if (!certify(start) || settled > open)
        return 2;
    total = dist[end];
    if (total == INT_MAX)
        return 3;

    for (int r = 0; r < ROWS; r++)
        for (int c = 0; c <= COLS; c++)
            drawn[r][c] = map[r][c];
    int along = 0;
    for (int u = end; u != start; u = from[u]) {
        if (drawn[u / COLS][u % COLS] == '*' || ++steps > CELLS)
            return 4;
        drawn[u / COLS][u % COLS] = '*';
        along += cost(u);
    }
    if (along != total)
        return 5;

    /* Entering costs differ only at the ends (both cost one). */
    dijkstra(end);
    back = dist[start];
    if (back != total)
        return 6;
    return (total * 3 + settled + steps) % 118 + 7;
}
