#include "fib.h"
#include <mach/mach.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
Fiber *cur; void *worker_sp;
extern const unsigned long fiber_need;
void split_load_page(void *); void direct_load_page(void *);
static double now(void) { return (double)clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
static size_t footprint(void) {
    task_vm_info_data_t i; mach_msg_type_number_t c = TASK_VM_INFO_COUNT;
    if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &c)) abort();
    return i.phys_footprint;
}
static void *map(size_t n) {
    void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(1); }
    return p;
}
static void init(Fiber *f, char *top, void *fn, void *arg) {
    uint64_t *s = (uint64_t *)(top - SWITCH_FRAME); memset(s, 0, SWITCH_FRAME);
    s[0] = (uint64_t)fn; s[1] = (uint64_t)arg; s[11] = (uint64_t)fib_start; f->sp = s;
}
static inline void resume(Fiber *f) { cur = f; fib_switch(&worker_sp, &f->sp); }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }
static double median(double *v, int n) { qsort(v, n, sizeof *v, cmp); return v[n / 2]; }
#define REPS 9

static void pingpong(void *a) { (void)a; for (;;) suspend(); }
static void bench_switch(void) {
    Fiber f; char *st = map(65536); init(&f, st + 65536, (void *)pingpong, 0);
    double v[REPS]; long n = 10000000;
    for (int r = 0; r < REPS; r++) { double t = now(); for (long i = 0; i < n; i++) resume(&f); v[r] = (now() - t) / n / 2; }
    printf("switch: %.2f ns one way\n", median(v, REPS));
}
static void bench_call(void) {
    static char st[65536] __attribute__((aligned(16))); void *top = st + sizeof st;
    Row r = { 1, 0, 0 }; double a[REPS], b[REPS], c[REPS], d[REPS]; long n = 20000000, m = 1000000;
    for (int k = 0; k < REPS; k++) {
        double t = now(); for (long i = 0; i < n; i++) leaf_add(&r); a[k] = (now() - t) / n;
        t = now(); for (long i = 0; i < n; i++) call_on(&r, (void *)leaf_add, top); b[k] = (now() - t) / n;
        t = now(); for (long i = 0; i < m; i++) leaf_format(&r); c[k] = (now() - t) / m;
        t = now(); for (long i = 0; i < m; i++) call_on(&r, (void *)leaf_format, top); d[k] = (now() - t) / m;
    }
    printf("trivial leaf:    direct %.2f ns, other stack %.2f ns\n", median(a, REPS), median(b, REPS));
    printf("formatting leaf: direct %.1f ns, other stack %.1f ns\n", median(c, REPS), median(d, REPS));
}
// Hand-flattened state machine: the best case for the stackless design.
typedef struct { long acc; int id; unsigned char state, times; } Sm;
static NOINLINE void sm_resume(Sm *s) {
    if (s->state == 0) { s->times = 3; s->state = 1; return; }
    Row r = { s->id, s->acc, 0 }; s->acc += leaf_format(&r) + 1; s->times = 3;
}
static void many(const char *mode, size_t n) {
    int split = !strcmp(mode, "split"), sm = !strcmp(mode, "machine");
    const size_t use = 65536, page = 16384; size_t each = split ? fiber_need : use + page;
    uint32_t *order = malloc(n * 4); for (size_t i = 0; i < n; i++) order[i] = i;
    for (size_t i = n - 1; i > 0; i--) { size_t j = arc4random_uniform(i + 1); uint32_t t = order[i]; order[i] = order[j]; order[j] = t; }
    Row warm = { 1, 1, 0 }; leaf_format(&warm);
    size_t m0 = footprint(); double t = now();
    Fiber *fs = 0; Sm *ms = 0; char *slab = 0;
    if (sm) { ms = map(n * sizeof *ms); for (size_t i = 0; i < n; i++) ms[i].id = i & 1023; }
    else {
        fs = map(n * sizeof *fs); if (split) slab = map(n * each);
        for (size_t i = 0; i < n; i++) {
            char *b = split ? slab + i * each : map(each);
            if (!split && mprotect(b, page, PROT_NONE)) { printf("mprotect failed at fiber %zu\n", i); exit(1); }
            init(&fs[i], b + each, split ? (void *)split_load_page : (void *)direct_load_page, (void *)(i & 1023));
        }
    }
    for (size_t i = 0; i < n; i++) { if (sm) sm_resume(&ms[i]); else resume(&fs[i]); }
    double create = (now() - t) / n; size_t m1 = footprint(); double v[REPS];
    for (int r = 0; r < REPS; r++) {
        t = now(); for (size_t i = 0; i < n; i++) { if (sm) sm_resume(&ms[order[i]]); else resume(&fs[order[i]]); }
        v[r] = (now() - t) / n;
    }
    size_t m2 = footprint();
    printf("%-8s n=%-8zu create+first run %7.0f ns | asleep %8.0f B | after work %8.0f B | resume+work %6.1f ns (random order)\n",
        mode, n, create, (double)(m1 - m0) / n, (double)(m2 - m0) / n, median(v, REPS));
}
// Paint the stack, run, and see how much was touched.
static void verify(int split) {
    size_t size = 65536; char *st = map(size); memset(st, 0xA5, size); Fiber f;
    init(&f, st + size, split ? (void *)split_load_page : (void *)direct_load_page, (void *)7);
    for (int i = 0; i < 1000; i++) resume(&f);
    size_t k = 0; while (k < size && (unsigned char)st[k] == 0xA5) k++;
    printf("%s: deepest use %zu B", split ? "split " : "direct", size - k);
    if (split) { printf(", computed %lu B: %s\n", fiber_need, size - k <= fiber_need ? "fits" : "TOO SMALL"); if (size - k > fiber_need) exit(1); }
    else puts("");
}
int main(int argc, char **argv) {
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    setvbuf(stdout, 0, _IOLBF, 0);
    if (argc == 3) { many(argv[1], strtoul(argv[2], 0, 10)); return 0; }
    verify(1); verify(0); bench_switch(); bench_call(); return 0;
}
