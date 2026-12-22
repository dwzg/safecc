/*
 * Vending machine controller: a table of (state, event) -> (action, next)
 * transitions with guard/action callbacks.  Drives a scripted session.
 */
#include <stdbool.h>
#include <stddef.h>

typedef enum { ST_IDLE, ST_CREDIT, ST_VENDING, ST_FAULT, ST_COUNT } state_t;
typedef enum { EV_COIN, EV_SELECT, EV_CANCEL, EV_DROPPED, EV_TIMEOUT, EV_SERVICE, EV_COUNT } event_t;

typedef struct machine machine_t;
typedef bool (*action_fn)(machine_t *m, int arg);

struct machine {
    state_t state;
    int credit;
    int selected;
    int stock[3];
    int cashbox;
    int refunded;
    int sold;
    int rejected;       /* events with no transition, or whose guard failed */
};

typedef struct {
    action_fn action;   /* NULL means the event is ignored in this state */
    state_t   next;     /* taken only if the action returns true */
} transition_t;

static const int price[3] = { 120, 75, 200 };

static bool add_coin(machine_t *m, int cents)
{
    switch (cents) {
    case 5: case 10: case 20: case 50: case 100: case 200:
        break;
    default:
        return false;
    }
    if (m->credit + cents > 500)
        return false;
    m->credit += cents;
    return true;
}

static bool refund(machine_t *m, int unused)
{
    (void)unused;
    m->refunded += m->credit;
    m->credit = 0;
    return true;
}

static bool start_vend(machine_t *m, int slot)
{
    if (slot < 0 || slot >= 3 || m->stock[slot] == 0 || m->credit < price[slot])
        return false;
    m->selected = slot;
    return true;
}

static bool complete_vend(machine_t *m, int unused)
{
    int p = price[m->selected];

    m->stock[m->selected]--;
    m->credit -= p;
    m->cashbox += p;
    m->sold++;
    m->selected = -1;
    return refund(m, unused);
}

static bool jammed(machine_t *m, int unused)
{
    m->stock[m->selected] = 0;
    return refund(m, unused);
}

static bool restock(machine_t *m, int count)
{
    for (int i = 0; i < 3; i++)
        if (m->stock[i] < count)
            m->stock[i] = count;
    return true;
}

static const transition_t table[ST_COUNT][EV_COUNT] = {
    [ST_IDLE] = {
        [EV_COIN]    = { add_coin,      ST_CREDIT },
        [EV_SERVICE] = { restock,       ST_IDLE },
    },
    [ST_CREDIT] = {
        [EV_COIN]    = { add_coin,      ST_CREDIT },
        [EV_SELECT]  = { start_vend,    ST_VENDING },
        [EV_CANCEL]  = { refund,        ST_IDLE },
        [EV_TIMEOUT] = { refund,        ST_IDLE },
    },
    [ST_VENDING] = {
        [EV_DROPPED] = { complete_vend, ST_IDLE },
        [EV_TIMEOUT] = { jammed,        ST_FAULT },
    },
    [ST_FAULT] = {
        [EV_SERVICE] = { restock,       ST_IDLE },
    },
};

static bool dispatch(machine_t *m, event_t ev, int arg)
{
    const transition_t *t = &table[m->state][ev];

    if (t->action == NULL || !t->action(m, arg)) {
        m->rejected++;
        return false;
    }
    m->state = t->next;
    return true;
}

int main(void)
{
    static const struct {
        event_t ev;
        int     arg;
        state_t expect;
    } script[] = {
        { EV_SELECT,  0,   ST_IDLE },       /* no money yet */
        { EV_COIN,    100, ST_CREDIT },
        { EV_COIN,    3,   ST_CREDIT },     /* not a coin */
        { EV_SELECT,  0,   ST_CREDIT },     /* 100 < 120 */
        { EV_COIN,    50,  ST_CREDIT },
        { EV_SELECT,  0,   ST_VENDING },
        { EV_CANCEL,  0,   ST_VENDING },    /* too late */
        { EV_DROPPED, 0,   ST_IDLE },       /* 30 back */
        { EV_COIN,    200, ST_CREDIT },
        { EV_COIN,    200, ST_CREDIT },
        { EV_COIN,    200, ST_CREDIT },     /* over the limit */
        { EV_SELECT,  7,   ST_CREDIT },
        { EV_SELECT,  1,   ST_VENDING },
        { EV_DROPPED, 0,   ST_IDLE },       /* 325 back, last of slot 1 */
        { EV_COIN,    100, ST_CREDIT },
        { EV_SELECT,  1,   ST_CREDIT },     /* sold out */
        { EV_TIMEOUT, 0,   ST_IDLE },       /* 100 back */
        { EV_COIN,    200, ST_CREDIT },
        { EV_SELECT,  2,   ST_VENDING },
        { EV_TIMEOUT, 0,   ST_FAULT },      /* 200 back */
        { EV_COIN,    50,  ST_FAULT },
        { EV_SERVICE, 4,   ST_IDLE },
    };
    machine_t m = { .state = ST_IDLE, .selected = -1, .stock = { 5, 1, 2 } };

    for (size_t i = 0; i < sizeof script / sizeof script[0]; i++) {
        dispatch(&m, script[i].ev, script[i].arg);
        if (m.state != script[i].expect)
            return 100 + (int)i;
    }

    if (m.credit != 0 || m.sold != 2 || m.cashbox != 195)
        return 1;
    if (m.refunded != 30 + 325 + 100 + 200)
        return 2;
    if (m.stock[0] != 4 || m.stock[1] != 4 || m.stock[2] != 4)
        return 3;
    return (m.refunded + m.cashbox + m.rejected) % 90 + 4;
}
