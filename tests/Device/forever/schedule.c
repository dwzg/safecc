/* A control loop as larger firmware has it: main sets things up and calls a
   function that does not return (C17 5.1.2.3p6). The loop is a do statement
   inside an if statement, two calls deep, and the function has parameters.
   Every turn runs the tasks of a table that are due and writes to the UART of
   the `virt` machine of QEMU at 0x10000000. schedule.out is the beginning of
   the output. */
struct uart {
  unsigned char thr, ier, fcr, lcr, mcr, lsr;
};
#define UART ((volatile struct uart *)0x10000000)

static void put(unsigned char c) {
  do { } while (!(UART->lsr & 0x20));
  UART->thr = c;
}

struct task { unsigned period, left; unsigned char name; };
static struct task tasks[3];

static void setup(void) {
  for (unsigned i = 0; i < 3; i++) {
    tasks[i].period = i + 1;
    tasks[i].left = i;
    tasks[i].name = (unsigned char)('a' + i);
  }
}

static void run(unsigned count, unsigned char end) {
  unsigned ticks = 0;
  if (count == 0) return;
  else {
    do {
      for (unsigned i = 0; i < count; i++) {
        if (tasks[i].left == 0) {
          put(tasks[i].name);
          tasks[i].left = tasks[i].period;
        }
        tasks[i].left--;
      }
      if (++ticks % 6 == 0) put(end);
      if (ticks == 60) ticks = 0;
    } while (1);
  }
}

static int start(unsigned count) {
  put('>');
  run(count, '\n');
  return 1;
}

int main(void) {
  setup();
  start(3);
  return 2;
}
