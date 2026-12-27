// tiny platformer core, headless build
// plays a recorded input tape and hashes the final state
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

// ------------------------------------------------------------------ types

typedef uint8_t  u8;
typedef uint32_t u32;
typedef int32_t  i32;
typedef int64_t  i64;
typedef i32      fx;        // 24.8 fixed point

#define FX(n)       ((fx)((n) * 256))
#define FX_INT(f)   ((f) >= 0 ? (f) / 256 : -((255 - (f)) / 256))
#define ARRAY_LEN(a) ((int)(sizeof(a) / sizeof((a)[0])))

typedef struct { fx x, y; } vec2;

enum { MAP_W = 24, MAP_H = 10, TILE = 16, MAX_ENTS = 32 };

typedef enum {
    ENT_NONE,
    ENT_PLAYER,
    ENT_SLIME,
    ENT_COIN,
    ENT_BULLET,
    ENT_COUNT
} ent_kind;

enum {
    BTN_LEFT  = 1 << 0,
    BTN_RIGHT = 1 << 1,
    BTN_JUMP  = 1 << 2,
    BTN_FIRE  = 1 << 3
};

typedef struct entity {
    ent_kind kind;
    vec2 pos, vel;
    fx   w, h;
    int  hp;
    int  timer;
    int  facing;
    bool on_ground;
    bool dead;
} entity;

typedef struct {
    entity ents[MAX_ENTS];
    char   tiles[MAP_H][MAP_W + 1];
    u32    rng;
    int    tick;
    int    score;
    int    coins;
    u8     prev_buttons;
} game;

static game g;

static const char *level1[MAP_H] = {
    "########################",
    "#......................#",
    "#......................#",
    "#...........o..........#",
    "#..........###.....o...#",
    "#.....o...........###..#",
    "#....###...............#",
    "#...............s......#",
    "#.P....s...##......o...#",
    "########################",
};

// ------------------------------------------------------------------ utils

static u32 rnd(void)
{
    u32 x = g.rng;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return g.rng = x;
}

static fx fx_clamp(fx v, fx lo, fx hi) { return v < lo ? lo : v > hi ? hi : v; }

static bool overlap(const entity *a, const entity *b)
{
    return a->pos.x < b->pos.x + b->w && b->pos.x < a->pos.x + a->w
        && a->pos.y < b->pos.y + b->h && b->pos.y < a->pos.y + a->h;
}

static bool solid_at(fx x, fx y)
{
    int tx = FX_INT(x) / TILE;
    int ty = FX_INT(y) / TILE;
    if (tx < 0 || ty < 0 || tx >= MAP_W || ty >= MAP_H) return true;
    return g.tiles[ty][tx] == '#';
}

static bool box_hits_map(vec2 p, fx w, fx h)
{
    for (fx y = p.y; ; y += FX(TILE)) {
        if (y > p.y + h - 1) y = p.y + h - 1;
        for (fx x = p.x; ; x += FX(TILE)) {
            if (x > p.x + w - 1) x = p.x + w - 1;
            if (solid_at(x, y)) return true;
            if (x == p.x + w - 1) break;
        }
        if (y == p.y + h - 1) break;
    }
    return false;
}

// ------------------------------------------------------------------ entities

static entity *spawn(ent_kind kind, fx x, fx y)
{
    static const struct { int w, h, hp; } defs[ENT_COUNT] = {
        [ENT_PLAYER] = { 12, 14, 3 },
        [ENT_SLIME]  = { 14, 10, 2 },
        [ENT_COIN]   = {  8,  8, 1 },
        [ENT_BULLET] = {  4,  2, 1 },
    };
    for (int i = 0; i < MAX_ENTS; i++) {
        entity *e = &g.ents[i];
        if (e->kind != ENT_NONE) continue;
        *e = (entity){
            .kind = kind,
            .pos = { x, y },
            .w = FX(defs[kind].w), .h = FX(defs[kind].h),
            .hp = defs[kind].hp,
            .facing = 1,
        };
        return e;
    }
    return NULL;
}

// move one axis at a time, stop at walls pixel by pixel
static bool move_axis(entity *e, fx dx, fx dy)
{
    fx step = FX(1);
    while (dx != 0 || dy != 0) {
        vec2 next = e->pos;
        fx sx = fx_clamp(dx, -step, step);
        fx sy = fx_clamp(dy, -step, step);
        next.x += sx;
        next.y += sy;
        if (box_hits_map(next, e->w, e->h)) return true;
        e->pos = next;
        dx -= sx;
        dy -= sy;
    }
    return false;
}

static void physics(entity *e)
{
    e->vel.y = fx_clamp(e->vel.y + 48, -FX(6), FX(6));
    if (move_axis(e, e->vel.x, 0)) {
        e->vel.x = 0;
        if (e->kind == ENT_SLIME) e->facing = -e->facing;
    }
    e->on_ground = false;
    if (move_axis(e, 0, e->vel.y)) {
        if (e->vel.y > 0) e->on_ground = true;
        e->vel.y = 0;
    }
}

static void update_player(entity *e, u8 buttons)
{
    u8 pressed = buttons & (u8)~g.prev_buttons;

    if (buttons & BTN_LEFT)  { e->vel.x -= 64; e->facing = -1; }
    if (buttons & BTN_RIGHT) { e->vel.x += 64; e->facing = 1; }
    if (!(buttons & (BTN_LEFT | BTN_RIGHT))) e->vel.x = e->vel.x * 3 / 4;
    e->vel.x = fx_clamp(e->vel.x, -FX(2), FX(2));

    if ((pressed & BTN_JUMP) && e->on_ground) e->vel.y = -FX(5);
    if ((pressed & BTN_FIRE) && e->timer == 0) {
        entity *b = spawn(ENT_BULLET, e->pos.x + FX(4), e->pos.y + FX(5));
        if (b) b->vel.x = e->facing * FX(4);
        e->timer = 10;
    }
    if (e->timer > 0) e->timer--;
    physics(e);
}

static void update_slime(entity *e)
{
    if (e->on_ground) {
        e->vel.x = 0;
        if (e->timer-- <= 0) {
            e->vel.y = -FX(2) - (fx)(rnd() % 256);
            e->vel.x = e->facing * FX(1);
            e->timer = 20 + (int)(rnd() % 30);
        }
    }
    physics(e);
}

static void update_bullet(entity *e)
{
    if (move_axis(e, e->vel.x, 0)) { e->dead = true; return; }
    for (int i = 0; i < MAX_ENTS; i++) {
        entity *o = &g.ents[i];
        if (o->kind != ENT_SLIME || o->dead || !overlap(e, o)) continue;
        e->dead = true;
        if (--o->hp == 0) {
            o->dead = true;
            g.score += 50;
        }
        return;
    }
}

static void touch(entity *pl)
{
    for (int i = 0; i < MAX_ENTS; i++) {
        entity *o = &g.ents[i];
        if (o == pl || o->dead || !overlap(pl, o)) continue;
        switch (o->kind) {
        case ENT_COIN:
            o->dead = true;
            g.coins++;
            g.score += 10;
            break;
        case ENT_SLIME:
            if (pl->vel.y > 0 && pl->pos.y < o->pos.y) {    // stomp
                o->dead = true;
                pl->vel.y = -FX(3);
                g.score += 100;
            } else {
                pl->hp--;
                pl->vel.x = pl->pos.x < o->pos.x ? -FX(2) : FX(2);
                pl->vel.y = -FX(2);
                if (pl->hp <= 0) pl->dead = true;
            }
            break;
        default:
            break;
        }
    }
}

// ------------------------------------------------------------------ game

static void load_level(const char **rows)
{
    g = (game){ .rng = 0xC0FFEE11u };
    for (int y = 0; y < MAP_H; y++) {
        for (int x = 0; x < MAP_W; x++) {
            char c = rows[y][x];
            fx px = FX(x * TILE), py = FX(y * TILE);
            g.tiles[y][x] = c == '#' ? '#' : ' ';
            if (c == 'P') spawn(ENT_PLAYER, px, py);
            if (c == 's') spawn(ENT_SLIME, px, py + FX(4));
            if (c == 'o') spawn(ENT_COIN, px + FX(4), py + FX(4));
        }
    }
}

static void tick(u8 buttons)
{
    for (int i = 0; i < MAX_ENTS; i++) {
        entity *e = &g.ents[i];
        if (e->dead) continue;
        switch (e->kind) {
        case ENT_PLAYER: update_player(e, buttons); touch(e); break;
        case ENT_SLIME:  update_slime(e); break;
        case ENT_BULLET: update_bullet(e); break;
        default: break;
        }
    }
    for (int i = 0; i < MAX_ENTS; i++)
        if (g.ents[i].dead) g.ents[i] = (entity){ 0 };
    g.prev_buttons = buttons;
    g.tick++;
}

typedef struct { u8 buttons; u8 frames; } tape_cell;

static const tape_cell tape[] = {
    { 0, 10 },
    { BTN_RIGHT, 20 },
    { BTN_RIGHT | BTN_FIRE, 4 },
    { BTN_RIGHT, 12 },
    { BTN_RIGHT | BTN_FIRE, 2 },
    { BTN_RIGHT | BTN_JUMP, 24 },
    { BTN_LEFT | BTN_JUMP, 30 },
    { BTN_LEFT, 6 },
    { BTN_JUMP, 25 },
    { BTN_RIGHT, 40 },
    { BTN_RIGHT | BTN_JUMP, 45 },
    { BTN_RIGHT | BTN_FIRE, 10 },
    { BTN_RIGHT | BTN_JUMP, 60 },
    { BTN_RIGHT, 60 },
    { BTN_LEFT | BTN_FIRE, 40 },
    { 0, 30 },
};

static u32 hash_state(void)
{
    u32 h = 2166136261u;
#define MIX(v) (h = (h ^ (u32)(v)) * 16777619u)
    for (int i = 0; i < MAX_ENTS; i++) {
        const entity *e = &g.ents[i];
        if (e->kind == ENT_NONE) continue;
        MIX(e->kind);
        MIX(e->pos.x);
        MIX(e->pos.y);
        MIX(e->vel.x);
        MIX(e->hp);
    }
    MIX(g.score);
    MIX(g.tick);
#undef MIX
    return h;
}

int main(void)
{
    load_level(level1);
    for (int i = 0; i < ARRAY_LEN(tape); i++)
        for (int f = 0; f < tape[i].frames; f++)
            tick(tape[i].buttons);

    u32 h = hash_state();
    h ^= h >> 16;
    h ^= h >> 8;
    if (g.coins == 0) return 1;     // tape no longer matches the level
    return (int)(h & 0xff);
}
