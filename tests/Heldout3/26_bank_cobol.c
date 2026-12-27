/* LEDGER01 - END OF MONTH RUN. AMOUNTS ARE IN CENTS, RATES IN 1/100 PERCENT. */

#define ACCT_COUNT   5
#define TRAN_COUNT   12
#define PENALTY_AMT  1500

struct account_record {
    long acct_number;
    char acct_type;             /* 'C' CHECKING  'S' SAVINGS */
    long acct_balance;
    long acct_limit;            /* OVERDRAFT */
    int  acct_tran_count;
};

struct tran_record {
    long tran_acct;
    char tran_code;             /* 'D' DEPOSIT  'W' WITHDRAWAL  'T' TRANSFER */
    long tran_amount;
    long tran_to;
};

static struct account_record account_table[ACCT_COUNT] = {
    { 100101L, 'C',  250000L,  50000L, 0 },
    { 100102L, 'S', 1200050L,      0L, 0 },
    { 100205L, 'C',   -1050L, 100000L, 0 },
    { 100317L, 'S',      99L,      0L, 0 },
    { 100400L, 'C',       0L,      0L, 0 }
};

static struct tran_record tran_table[TRAN_COUNT] = {
    { 100101L, 'D', 312545L, 0L },      { 100101L, 'W', 80000L, 0L },
    { 100205L, 'W',  98950L, 0L },      { 100205L, 'W', 1L, 0L },
    { 100102L, 'T', 200000L, 100400L }, { 100317L, 'W', 100L, 0L },
    { 100999L, 'D',   5000L, 0L },      { 100400L, 'T', 199999L, 100317L },
    { 100101L, 'X',    100L, 0L },      { 100102L, 'D', 33333L, 0L },
    { 100400L, 'T',      1L, 100888L }, { 100101L, 'D', -5L, 0L }
};

static long total_debits, total_credits, total_interest;
static int  reject_count;

static struct account_record *find_account(long acct_number)
{
    int low = 0, high = ACCT_COUNT - 1;

    while (low <= high) {
        int middle = (low + high) / 2;
        if (account_table[middle].acct_number == acct_number)
            return &account_table[middle];
        if (account_table[middle].acct_number < acct_number)
            low = middle + 1;
        else
            high = middle - 1;
    }
    return 0;
}

static void post_transaction(const struct tran_record *tran)
{
    struct account_record *from = find_account(tran->tran_acct);
    struct account_record *to = 0;

    if (from == 0 || tran->tran_amount <= 0) goto reject;
    if (tran->tran_code == 'D') {
        from->acct_balance += tran->tran_amount;
        total_credits += tran->tran_amount;
    } else if (tran->tran_code == 'W' || tran->tran_code == 'T') {
        if (tran->tran_code == 'T' && (to = find_account(tran->tran_to)) == 0) goto reject;
        if (from->acct_balance + from->acct_limit < tran->tran_amount) goto reject;
        from->acct_balance -= tran->tran_amount;
        total_debits += tran->tran_amount;
        if (to != 0) {
            to->acct_balance += tran->tran_amount;
            total_credits += tran->tran_amount;
            to->acct_tran_count++;
        }
    } else
        goto reject;
    from->acct_tran_count++;
    return;
reject:
    reject_count++;
}

/* INTEREST FOR ONE MONTH, HALF A CENT ROUNDS TO THE EVEN CENT */
static long compute_interest(long balance, int annual_rate)
{
    long long product = (long long)balance * annual_rate;
    long long interest = product / 120000, rest = product % 120000;

    if (rest > 60000 || (rest == 60000 && interest % 2 != 0))
        interest++;
    return (long)interest;
}

int main(void)
{
    long opening = 0, closing = 0, amount;
    int i;

    for (i = 0; i < ACCT_COUNT; i++) opening += account_table[i].acct_balance;
    for (i = 0; i < TRAN_COUNT; i++) post_transaction(&tran_table[i]);
    for (i = 0; i < ACCT_COUNT; i++) {
        struct account_record *acct = &account_table[i];
        if (acct->acct_type == 'S') {
            amount = compute_interest(acct->acct_balance, 375);
            acct->acct_balance += amount;
            total_interest += amount;
        } else if (acct->acct_balance < 0) {
            acct->acct_balance -= PENALTY_AMT;
            total_debits += PENALTY_AMT;
        }
        closing += acct->acct_balance;
    }

    /* PROOF: THE BOOKS HAVE TO BALANCE */
    if (opening + total_credits - total_debits + total_interest != closing) return 255;
    return (int)((closing / 100 + closing % 100 + total_interest + reject_count) % 250);
}
