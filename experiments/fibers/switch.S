// arm64 (Apple). x18 is reserved by the platform and never touched.
.text
.p2align 4
// void fib_switch(void **save_sp, void **load_sp)
.globl _fib_switch
_fib_switch:
    sub  sp, sp, #160
    stp  x19, x20, [sp, #0]
    stp  x21, x22, [sp, #16]
    stp  x23, x24, [sp, #32]
    stp  x25, x26, [sp, #48]
    stp  x27, x28, [sp, #64]
    stp  x29, x30, [sp, #80]
    stp  d8,  d9,  [sp, #96]
    stp  d10, d11, [sp, #112]
    stp  d12, d13, [sp, #128]
    stp  d14, d15, [sp, #144]
    mov  x9, sp
    str  x9, [x0]
    ldr  x9, [x1]
    mov  sp, x9
    ldp  x19, x20, [sp, #0]
    ldp  x21, x22, [sp, #16]
    ldp  x23, x24, [sp, #32]
    ldp  x25, x26, [sp, #48]
    ldp  x27, x28, [sp, #64]
    ldp  x29, x30, [sp, #80]
    ldp  d8,  d9,  [sp, #96]
    ldp  d10, d11, [sp, #112]
    ldp  d12, d13, [sp, #128]
    ldp  d14, d15, [sp, #144]
    add  sp, sp, #160
    br   x30            // not `ret`: this never returns to its caller, so `ret` always mispredicts

// First entry to a fiber: x19 = function, x20 = argument.
.p2align 4
.globl _fib_start
_fib_start:
    mov  x0, x20
    blr  x19
    brk  #1

// long call_on(void *arg, void *fn, void *stack): run fn(arg) on another stack.
.p2align 4
.globl _call_on
_call_on:
    stp  x29, x30, [sp, #-16]!
    mov  x29, sp
    mov  sp, x2
    blr  x1
    mov  sp, x29
    ldp  x29, x30, [sp], #16
    ret
