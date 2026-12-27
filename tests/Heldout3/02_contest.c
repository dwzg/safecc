#include <stdint.h>
typedef long long ll;
typedef unsigned long long ull;
#define FOR(i,a,b) for (int i = (a); i < (b); i++)
#define MAXN 20005
const ll MOD = 1000000007LL;

int p[MAXN], cnt;
char comp[MAXN];
ll dp[1005];
int par[205], n, m;

ll pw(ll b, ll e) {
    ll r = 1;
    b %= MOD;
    while (e) {
        if (e & 1) r = r * b % MOD;
        b = b * b % MOD;
        e >>= 1;
    }
    return r;
}

ll C(int a, int b) {
    if (b < 0 || b > a) return 0;
    ll x = 1, y = 1;
    FOR(i, 0, b) { x = x * (a - i) % MOD; y = y * (i + 1) % MOD; }
    return x * pw(y, MOD - 2) % MOD;
}

int find(int x) { return par[x] == x ? x : (par[x] = find(par[x])); }

int max(int a, int b) { return a > b ? a : b; }

/* A: count primes and the largest gap */
int solveA(void) {
    int gap = 0;
    FOR(i, 2, MAXN) {
        if (!comp[i]) p[cnt++] = i;
        for (int j = 0; j < cnt && i * p[j] < MAXN; j++) {
            comp[i * p[j]] = 1;
            if (i % p[j] == 0) break;
        }
    }
    FOR(i, 1, cnt) gap = max(gap, p[i] - p[i-1]);
    return cnt + gap;
}

/* B: coin change */
ll solveB(void) {
    int c[] = {1, 2, 5, 10, 20, 50, 100, 200};
    dp[0] = 1;
    FOR(i, 0, 8) FOR(j, c[i], 1001) dp[j] = (dp[j] + dp[j - c[i]]) % MOD;
    return dp[1000];
}

/* C: minimum spanning tree on a generated graph */
ll solveC(void) {
    static int u[2000], v[2000], w[2000], id[2000];
    ull s = 12345;
    n = 200; m = 2000;
    FOR(i, 0, n) par[i] = i;
    FOR(i, 0, m) {
        s = (s * 1103515245ULL + 12345ULL) & 0x7fffffffULL;
        u[i] = i < n - 1 ? i : (int)(s / 7 % n);
        v[i] = i < n - 1 ? i + 1 : (int)(s / 1009 % n);
        w[i] = (int)(s / 65536 % 1000) + (i < n - 1 ? 500 : 0);
        id[i] = i;
    }
    FOR(i, 1, m) {
        int x = id[i], j = i - 1;
        while (j >= 0 && w[id[j]] > w[x]) { id[j+1] = id[j]; j--; }
        id[j+1] = x;
    }
    ll ans = 0;
    FOR(i, 0, m) {
        int a = find(u[id[i]]), b = find(v[id[i]]);
        if (a != b) { par[a] = b; ans += w[id[i]]; }
    }
    return ans;
}

int main(void) {
    ll a = solveA(), b = solveB(), c = solveC();
    ll d = C(1000, 500);
    if (C(10, 3) != 120 || b != 321335886LL) return 1;
    return (int)((a * 31 + b * 17 + c * 7 + d) % 251);
}
