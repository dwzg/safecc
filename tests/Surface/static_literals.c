/* Compound literals outside the body of a function (C17 6.5.2.5p5): objects
   with static storage duration, which are initialized before the program
   starts and can be changed. */
struct pt { int x, y; };
struct node { const char *name; struct node *next; struct pt at; const int *vals; };
typedef int triple[3];
int *gp = (int[]){ 4, 5, 6 };
struct pt *gpt = &(struct pt){ .y = 7 };
const char *gs = (const char[]){ "hey" };
static int size = sizeof (int[]){ 1, 2, 3, 4, 5 };
static struct node list = { "a", &(struct node){ "bc", &(struct node){ .name = "d", .vals = (triple){ [1] = 8 } }, { 1, 2 }, (int[]){ 9, 10 } },
  .at = { 3, 4 } };
struct pt *const ends[] = { (struct pt[]){ { 1, 2 }, { 3, 4 } }, 1 + (struct pt[]){ [1].x = 5 }, &((struct pt[3]){ [2] = { 6, 7 } })[2] };
int *one = &(int){ 1 };
double *half = &(double){ 0.5 };
int (*fn[])(int) = { 0 };
unsigned char *mem = (unsigned char[4]){ 0xff, [3] = 1 };
static int *next(void) { static int n; return &gp[n++]; }
int main(void) {
  int r = 0;
  if (gp[0] + gp[2] != 10 || gpt->x || gpt->y != 7 || gs[1] != 'e' || gs[3] || size != 5 * sizeof(int)) return 1;
  gp[1] += 20; gpt->x = 2;
  if (gp[1] != 25 || gpt->x + gpt->y != 9) return 2;
  for (struct node *n = &list; n; n = n->next) r = r * 10 + n->at.x + (n->name[1] ? 2 : 0) + (n->vals ? n->vals[1] : 0);
  if (r != 300 + 10 * (1 + 2 + 10) + 8) return 3;
  if (ends[0][1].y != 4 || ends[1]->x != 5 || ends[1]->y || ends[2]->x != 6 || ends[2]->y != 7) return 4;
  if (++*one != 2 || (*half += 1) != 1.5 || fn[0]) return 5;
  if (mem[0] != 255 || mem[1] || mem[3] != 1) return 6;
  *next() = 1; *next() = 2;
  return gp[0] + gp[1] + gp[2] - 9 + ((int[]){ 0, 1 })[0];
}
