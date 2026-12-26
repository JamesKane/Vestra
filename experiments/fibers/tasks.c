// The suspending call chain: load_page -> retry -> page_body -> db_user -> suspend.
// Built twice. With SPLIT, calls to non-suspending code go to the worker's stack,
// as a compiler would arrange from the capability row.
#include "fib.h"
#ifdef SPLIT
#define LEAF(f, a) call_on((a), (void *)(f), worker_sp)
#define NAME(x) split_##x
#else
#define LEAF(f, a) f(a)
#define NAME(x) direct_##x
#endif
typedef struct { int id; long acc; } Env;
NOINLINE long NAME(db_user)(int id, long acc) {
    suspend();                       // wait for the "reply"
    Row r = { id, acc, 0 };
    return (*(volatile int *)&r.id >= 0) ? LEAF(leaf_format, &r) : 0;
}
NOINLINE long NAME(page_body)(void *env) { Env *e = env; return NAME(db_user)(e->id, e->acc) + 1; }
NOINLINE long NAME(retry)(int times, long (*body)(void *), void *env) {
    while (times-- > 0) { long v = body(env); if (v >= 0) return v; }
    return body(env);
}
NOINLINE void NAME(load_page)(void *arg) {
    Env e = { (int)(intptr_t)arg, 0 };
    for (;;) e.acc += NAME(retry)(3, NAME(page_body), &e);
}
