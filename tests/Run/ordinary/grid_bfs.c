/* Breadth-first search on a grid maze with a queue in an array: the
   length of the shortest path from one corner to the other. */
#define W 8
#define H 6

static const char maze[H][W + 1] = {
  "..#.....",
  ".##.###.",
  "....#...",
  "#.#.#.#.",
  "..#...#.",
  "#...#...",
};

struct point { int x, y; };

static int bfs(void) {
  int dist[H][W];
  struct point queue[W * H];
  int head = 0, tail = 0;
  for (int y = 0; y < H; y++)
    for (int x = 0; x < W; x++) dist[y][x] = -1;
  dist[0][0] = 0;
  queue[tail].x = 0;
  queue[tail].y = 0;
  tail++;
  static const int dx[4] = {1, -1, 0, 0}, dy[4] = {0, 0, 1, -1};
  while (head < tail) {
    struct point p = queue[head++];
    for (int d = 0; d < 4; d++) {
      int nx = p.x + dx[d], ny = p.y + dy[d];
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      if (maze[ny][nx] == '#' || dist[ny][nx] >= 0) continue;
      dist[ny][nx] = dist[p.y][p.x] + 1;
      queue[tail].x = nx;
      queue[tail].y = ny;
      tail++;
    }
  }
  return dist[H - 1][W - 1];
}

int main(void) { return bfs(); }
