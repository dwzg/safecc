#include "vec.h"

const double half = 0.5;

double dot(struct vec a, struct vec b) { return a.x * b.x + a.y * b.y; }

long double scale(struct wide w, int k) {
  acc = (w.v + w.f) * k + acc;
  return acc;
}

float halve(float x) { return (float)(x * half); }
