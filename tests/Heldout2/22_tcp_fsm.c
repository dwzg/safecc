/* TCP connection management (RFC 9293, section 3): state machine, sequence
 * arithmetic, retransmission and orderly release, with two endpoints joined
 * by a wire that loses, duplicates and reorders segments. */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

typedef enum {
    CLOSED, LISTEN, SYN_SENT, SYN_RCVD, ESTABLISHED, FIN_WAIT_1,
    FIN_WAIT_2, CLOSE_WAIT, CLOSING, LAST_ACK, TIME_WAIT, NSTATES
} TcpState;

enum { FIN = 0x01, SYN = 0x02, RST = 0x04, ACK = 0x10 };
enum { MSS = 32, SNDBUF = 512, WINDOW = 128, RTO_TICKS = 6, MSL_TICKS = 20, MAX_RETRIES = 12 };

typedef struct {
    uint32_t seq, ack;
    uint8_t  flags;
    uint8_t  len;
    uint16_t wnd;
    uint8_t  data[MSS];
} Segment;

typedef struct Tcb {
    TcpState state;
    uint32_t iss, snd_una, snd_nxt;
    uint32_t snd_wnd;
    uint32_t irs, rcv_nxt;
    uint8_t  sndbuf[SNDBUF];        /* everything the application ever sends */
    uint32_t snd_total;
    bool     fin_wanted, need_ack;
    int      rto, backoff, timer_2msl;
    uint32_t visited;               /* bit per state */
    void   (*deliver)(struct Tcb *, const uint8_t *, size_t);
    void   (*emit)(struct Tcb *, const Segment *);
    void    *user;
    unsigned sent, retransmitted, resets;
} Tcb;

#define SEQ_LT(a, b)  ((uint32_t)((a) - (b)) >= 0x80000000u)
#define SEQ_LEQ(a, b) (!SEQ_LT(b, a))

static void enter(Tcb *t, TcpState s)
{
    t->state = s;
    t->visited |= 1u << s;
    if (s == TIME_WAIT)
        t->timer_2msl = 2 * MSL_TICKS;
}

static void send_segment(Tcb *t, uint32_t seq, uint8_t flags, const uint8_t *p, size_t n)
{
    Segment s = { .seq = seq, .flags = flags, .len = (uint8_t)n, .wnd = WINDOW };
    for (size_t i = 0; i < n; i++)
        s.data[i] = p[i];
    if (flags & ACK)
        s.ack = t->rcv_nxt;
    t->need_ack = false;
    t->sent++;
    t->emit(t, &s);
}

/* Sequence number of the FIN: right after SYN and all data. */
static uint32_t fin_seq(const Tcb *t) { return t->iss + 1 + t->snd_total; }

static bool can_send_data(const Tcb *t)
{
    return t->state == ESTABLISHED || t->state == CLOSE_WAIT || t->state == FIN_WAIT_1
        || t->state == CLOSING || t->state == LAST_ACK;
}

/* Send what the window allows, starting at `from`. */
static void output(Tcb *t, uint32_t from, bool once)
{
    if (!can_send_data(t))
        return;
    uint32_t limit = t->snd_una + t->snd_wnd;
    while (SEQ_LT(from, fin_seq(t)) && SEQ_LT(from, limit)) {
        uint32_t off = from - t->iss - 1;
        uint32_t n = t->snd_total - off;
        if (n > MSS)
            n = MSS;
        if (n > limit - from)
            n = limit - from;
        send_segment(t, from, ACK, t->sndbuf + off, n);
        from += n;
        if (SEQ_LT(t->snd_nxt, from))
            t->snd_nxt = from;
        if (once)
            return;
    }
    if (t->fin_wanted && from == fin_seq(t)) {
        send_segment(t, from, FIN | ACK, NULL, 0);
        if (t->snd_nxt == from) {
            t->snd_nxt = from + 1;
            enter(t, t->state == ESTABLISHED ? FIN_WAIT_1 : t->state == CLOSE_WAIT ? LAST_ACK : t->state);
        }
    }
}

static void tcp_open(Tcb *t, uint32_t iss, bool active)
{
    t->iss = t->snd_una = iss;
    t->snd_nxt = iss + 1;
    t->backoff = 0;
    if (!active) {
        enter(t, LISTEN);
        return;
    }
    enter(t, SYN_SENT);
    send_segment(t, iss, SYN, NULL, 0);
}

static void tcp_write(Tcb *t, const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n && t->snd_total < SNDBUF; i++)
        t->sndbuf[t->snd_total++] = p[i];
    output(t, t->snd_nxt, false);
}

static void tcp_close(Tcb *t)
{
    t->fin_wanted = true;
    output(t, t->snd_nxt, false);
}

static void on_ack(Tcb *t, const Segment *s)
{
    if (SEQ_LT(t->snd_una, s->ack) && SEQ_LEQ(s->ack, t->snd_nxt)) {
        t->snd_una = s->ack;
        t->rto = 0;
        t->backoff = 0;
    }
    t->snd_wnd = s->wnd;
    if (t->fin_wanted && t->snd_una == fin_seq(t) + 1) {        /* our FIN is acknowledged */
        switch (t->state) {
        case FIN_WAIT_1: enter(t, FIN_WAIT_2); break;
        case CLOSING:    enter(t, TIME_WAIT); break;
        case LAST_ACK:   enter(t, CLOSED); break;
        default: break;
        }
    }
}

static void tcp_input(Tcb *t, const Segment *s)
{
    if (t->state == CLOSED)
        return;
    if (s->flags & RST) {
        t->resets++;
        enter(t, CLOSED);
        return;
    }
    if (t->state == LISTEN || t->state == SYN_SENT) {
        if (!(s->flags & SYN))
            return;
        t->irs = s->seq;
        t->rcv_nxt = s->seq + 1;
        t->snd_wnd = s->wnd;
        if (t->state == LISTEN || !(s->flags & ACK)) {
            enter(t, SYN_RCVD);
            send_segment(t, t->iss, SYN | ACK, NULL, 0);
        } else if (s->ack == t->iss + 1) {
            t->snd_una = s->ack;
            t->rto = 0;
            enter(t, ESTABLISHED);
            t->need_ack = true;
            output(t, t->snd_nxt, false);
        }
        return;
    }

    uint32_t seg_len = s->len + ((s->flags & (SYN | FIN)) ? 1u : 0u);
    if (seg_len > 0)
        t->need_ack = true;                     /* duplicates are acknowledged too */
    if (s->flags & SYN)
        return;
    if (!(s->flags & ACK))
        return;
    if (t->state == SYN_RCVD) {
        if (s->ack != t->iss + 1 && !SEQ_LT(t->iss + 1, s->ack))
            return;
        enter(t, ESTABLISHED);
    }
    on_ack(t, s);

    /* in-order data only; an overlapping prefix is trimmed */
    uint32_t skip = t->rcv_nxt - s->seq;
    if (skip <= s->len && (s->len > skip || (s->flags & FIN))) {
        size_t n = s->len - skip;
        if (n > 0)
            t->deliver(t, s->data + skip, n);
        t->rcv_nxt += (uint32_t)n;
        if (s->flags & FIN) {
            t->rcv_nxt++;
            switch (t->state) {
            case ESTABLISHED: enter(t, CLOSE_WAIT); break;
            case FIN_WAIT_1:  enter(t, CLOSING); break;
            case FIN_WAIT_2:  enter(t, TIME_WAIT); break;
            default: break;
            }
        }
    }
    output(t, t->snd_nxt, false);
}

static void tcp_tick(Tcb *t)
{
    if (t->state == TIME_WAIT && --t->timer_2msl == 0)
        enter(t, CLOSED);
    if (t->state == CLOSED || t->state == LISTEN)
        return;
    if (t->snd_una != t->snd_nxt && ++t->rto >= RTO_TICKS << (t->backoff < 3 ? t->backoff : 3)) {
        t->rto = 0;
        t->retransmitted++;
        if (++t->backoff > MAX_RETRIES) {
            send_segment(t, t->snd_nxt, RST, NULL, 0);
            enter(t, CLOSED);
            return;
        }
        if (t->state == SYN_SENT)
            send_segment(t, t->iss, SYN, NULL, 0);
        else if (t->state == SYN_RCVD)
            send_segment(t, t->iss, SYN | ACK, NULL, 0);
        else
            output(t, t->snd_una, true);
    }
    if (t->need_ack)
        send_segment(t, t->snd_nxt, ACK, NULL, 0);
}

/* ------------------------------------------------------------ simulation */

enum { WIRE_SLOTS = 64 };

typedef struct { bool used; int due; int to; Segment seg; } InFlight;
typedef struct { uint8_t bytes[SNDBUF]; size_t n; int id; } App;

static InFlight wire[WIRE_SLOTS];
static uint32_t rng;
static int now, loss_percent;
static unsigned lost, overflow;

static uint32_t rnd(uint32_t n)
{
    rng = rng * 1664525u + 1013904223u;
    return (rng >> 16) % n;
}

static void wire_emit(Tcb *t, const Segment *s)
{
    const App *app = t->user;
    int copies = rnd(100) < 5 ? 2 : 1;
    if ((int)rnd(100) < loss_percent) {
        lost++;
        return;
    }
    for (int i = 0; i < WIRE_SLOTS && copies > 0; i++) {
        if (!wire[i].used) {
            wire[i] = (InFlight){ true, now + 1 + (int)rnd(3), !app->id, *s };
            copies--;
        }
    }
    overflow += (unsigned)copies;
}

static void app_deliver(Tcb *t, const uint8_t *p, size_t n)
{
    App *app = t->user;
    while (n-- > 0 && app->n < sizeof app->bytes)
        app->bytes[app->n++] = *p++;
}

/* Returns the time of completion, or -1. */
static int scenario(uint32_t seed, int loss, size_t na, size_t nb, bool simultaneous, uint32_t *h)
{
    static Tcb end[2];
    static App app[2];
    uint8_t msg[SNDBUF];

    rng = seed;
    loss_percent = loss;
    for (int i = 0; i < WIRE_SLOTS; i++)
        wire[i].used = false;
    for (int i = 0; i < 2; i++) {
        app[i] = (App){ .id = i };
        end[i] = (Tcb){ .deliver = app_deliver, .emit = wire_emit, .user = &app[i] };
    }
    now = 0;
    tcp_open(&end[1], 0xFFFFFF80u, false);      /* sequence numbers will wrap */
    tcp_open(&end[0], 0x7FFFFFF0u, true);

    for (size_t i = 0; i < sizeof msg; i++)
        msg[i] = (uint8_t)(i * 7 + seed);
    tcp_write(&end[0], msg, na);
    tcp_write(&end[1], msg + 1, nb);
    for (now = 1; now < 3000; now++) {
        for (int i = 0; i < WIRE_SLOTS; i++)
            if (wire[i].used && wire[i].due <= now) {
                Segment s = wire[i].seg;
                wire[i].used = false;
                tcp_input(&end[wire[i].to], &s);
            }
        if (end[0].state == ESTABLISHED && app[0].n == nb && !end[0].fin_wanted)
            tcp_close(&end[0]);
        if (!end[1].fin_wanted && (end[1].state == CLOSE_WAIT
                                   || (simultaneous && end[0].fin_wanted && end[1].state == ESTABLISHED)))
            tcp_close(&end[1]);
        tcp_tick(&end[0]);
        tcp_tick(&end[1]);
        if (end[0].state == CLOSED && end[1].state == CLOSED)
            break;
    }
    if (now == 3000 || app[1].n != na || app[0].n != nb || end[0].resets + end[1].resets)
        return -1;
    for (size_t i = 0; i < na; i++)
        if (app[1].bytes[i] != msg[i])
            return -1;
    for (size_t i = 0; i < nb; i++)
        if (app[0].bytes[i] != msg[i + 1])
            return -1;
    for (int i = 0; i < 2; i++)
        *h = ((*h * 37 + end[i].sent) * 37 + end[i].retransmitted) * 37 + end[i].visited;
    *h = *h * 37 + (uint32_t)now;
    return now;
}

int main(void)
{
    static const struct { uint32_t seed; int loss; size_t na, nb; bool simultaneous; } runs[] = {
        { 1, 0, 100, 50, false }, { 2, 10, 500, 0, false }, { 3, 20, 300, 511, false },
        { 4, 0, 10, 10, true }, { 5, 25, 200, 200, true }, { 6, 15, 0, 0, false },
        { 7, 35, 480, 333, false }, { 8, 5, 511, 511, true },
    };
    uint32_t h = 11;
    int clean = 0;
    for (size_t i = 0; i < sizeof runs / sizeof runs[0]; i++) {
        int t = scenario(runs[i].seed, runs[i].loss, runs[i].na, runs[i].nb, runs[i].simultaneous, &h);
        if (t < 0)
            return 1 + (int)i;
        if (runs[i].loss == 0 && i == 0)
            clean = t;
    }
    if (clean > 100 || overflow != 0)
        return 10;
    h = h * 37 + lost;
    return 11 + (int)((h ^ h >> 14) % 239u);
}
