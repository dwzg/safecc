/* goto in the safe profile (C17 6.8.6.1): a jump forwards past code, a
   loop made of a label and a backward jump, jumps out of loops, blocks and
   a switch, a jump between the branches of an if, and jumps into a loop
   and into a block, whose objects are made anew (C17 6.2.4p6). The check
   takes each label from what every jump to it brings. */
static int cleanup(int c) {
    int r;
    int x;
    r = -1;
    if (c) goto out;
    x = 5;
    r = x + 1;
out:
    return r;
}

static int retry(void) {
    int i = 0;
again:
    i++;
    if (i < 3) goto again;
    return i;
}

static int search(int limit) {
    int s = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            s += i * j;
            if (s > limit) goto done;
        }
done:
    return s;
}

static int blocks(void) {
    int n = 0;
top:
    {
        int t = n;
        n = t + 1;
        if (n < 5) goto top;
    }
    return n;
}

static int branches(int x) {
    if (x) {
    l:
        return x + 1;
    } else {
        x = 2;
        goto l;
    }
}

static int leave_switch(int x) {
    switch (x) {
    case 1:
        goto out;
    default:
        break;
    }
    return 0;
out:
    return 7;
}

static int into_loop(void) {
    int i = 0;
    goto mid;
    while (i < 10) {
        i += 2;
    mid:
        i++;
    }
    return i;
}

static int into_block(int k) {
    goto in;
    {
        int y;
    in:
        y = k * 3;
        return y;
    }
}

int main(void) {
    int s = cleanup(0) + cleanup(1);   /* 6 - 1 = 5 */
    s += retry();                      /* 3 */
    s += search(10);                   /* 11 */
    s += blocks();                     /* 5 */
    s += branches(0) + branches(4);    /* 3 + 5 */
    s += leave_switch(1) + leave_switch(2); /* 7 */
    s += into_loop();                  /* 10 */
    s += into_block(4);                /* 12 */
    return s;
}
