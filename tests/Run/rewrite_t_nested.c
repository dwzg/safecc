/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
typedef unsigned U; U f(U (*cb)(U (*)(U), U), U n); U f(U (*cb)(U (*)(U), U), U n); static U tw(U x) { return 2 * x; } static U ap(U (*g)(U), U x) { return g(x) + 1; } U f(U (*cb)(U (*)(U), U), U n) { return cb(tw, n); } int main(void) { return f(ap, 4); }
