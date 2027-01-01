/* Calls the library of `vmath.vst` from eight threads at once. With an
 * argument, overflows in it, which must end the program and not return. */
#include <pthread.h>
#include <stdio.h>
#include <stdint.h>
extern int32_t vm_add(int32_t, int32_t), vm_args(void), vm_big(int32_t), vm_fiber(int32_t);
static void *work(void *p) { long bad = 0; for (int i = 0; i < 2000; i++) { if (vm_big(i & 63) != (i & 63) + 1) bad++; if (vm_fiber(i) != i + 2) bad++; } return (void *)bad; }
int main(int argc, char **argv) {
    pthread_t t[8]; long bad = 0;
    for (int i = 0; i < 8; i++) pthread_create(&t[i], 0, work, 0);
    for (int i = 0; i < 8; i++) { void *r; pthread_join(t[i], &r); bad += (long)r; }
    printf("add=%d args=%d bad=%ld\n", vm_add(2, 3), vm_args(), bad);
    if (argc > 1) { vm_add(INT32_MAX, 1); puts("returned"); }
    return 0;
}
