#include "fib.h"
#include <stdio.h>
NOINLINE long leaf_format(Row *r) {
    char buf[512];
    int n = snprintf(buf, sizeof buf, "{\"id\":%d,\"acc\":%ld,\"x\":%.3f}", r->id, r->acc, r->acc * 0.5);
    r->out = n + buf[n - 2];
    return r->out;
}
NOINLINE long leaf_add(Row *r) { r->acc += r->id; return r->acc; }
