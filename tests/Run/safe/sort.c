/* Arrays of integers of static storage duration with initialisers
   (C17 6.7.9p21: the rest is zero), sorted and searched in place. The
   compound assignments and the increments of an element read it and
   store it (C17 6.5.16.2p3, 6.5.2.4p2). */
static short v[10] = {7, -3, 12, 0, 5, [7] = 9, 1};
static unsigned char seen[13];
_Bool odd[10];
static long total[2] = {1000000, -1};

static void sort(int n) {
    for (int i = 1; i < n; i++) {
        short x = v[i];
        int j = i;
        while (j > 0 && v[j - 1] > x) {
            v[j] = v[j - 1];
            j--;
        }
        v[j] = x;
    }
}

static int find(short x, int n) {
    int lo = 0, hi = n - 1;
    while (lo <= hi) {
        int mid = lo + (hi - lo) / 2;
        if (v[mid] == x) return mid;
        if (v[mid] < x) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}

int main(void) {
    sort(10);
    int r = find(9, 10) * 3 + find(-3, 10) + find(4, 10);
    for (unsigned i = 0; i < 10; i++) {
        odd[i] = v[i] & 1;
        seen[(v[i] + 13) % 13]++;
        total[odd[i]] += v[i];
    }
    v[2] <<= 2;
    v[3]--;
    ++v[4];
    r += v[2]++ + v[3] + v[4] + seen[0] + seen[1] * 2 + odd[9];
    r += (int)(total[0] - 1000000) + (int)total[1];
    return r & 127;
}
