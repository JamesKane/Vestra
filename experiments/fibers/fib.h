#pragma once
#include <stddef.h>
#include <stdint.h>
#define NOINLINE __attribute__((noinline))
#define SWITCH_FRAME 160   /* fib_switch */
#define CALL_ON_FRAME 16   /* call_on */
typedef struct { void *sp; } Fiber;
extern Fiber *cur;         /* one worker, so a global stands in for a register */
extern void *worker_sp;
void fib_switch(void **save_sp, void **load_sp);
void fib_start(void);
long call_on(void *arg, void *fn, void *stack);
static inline void suspend(void) { fib_switch(&cur->sp, &worker_sp); }
typedef struct { int id; long acc; long out; } Row;
long leaf_format(Row *r);  /* non-suspending, wants a deep stack */
long leaf_add(Row *r);     /* non-suspending, trivial */
