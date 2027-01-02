# What a boot loader does on `x86_64` before the image runs: long mode, with the
# first GiB mapped as it is, and SSE. QEMU starts it in 32-bit mode.
.intel_syntax noprefix
.code32
.section .multiboot, "a"
.long 0x1BADB002, 0, -0x1BADB002
.text
.globl stub
stub:
    cli
    mov dword ptr [pml4], offset pdpt + 3
    mov dword ptr [pdpt], offset pd + 3
    mov edi, offset pd
    mov eax, 0x83
    mov ecx, 512
1:  mov [edi], eax
    add eax, 0x200000
    add edi, 8
    loop 1b
    mov eax, offset pml4
    mov cr3, eax
    mov eax, cr4
    or eax, 0x620
    mov cr4, eax
    mov ecx, 0xC0000080
    rdmsr
    or eax, 0x100
    wrmsr
    mov eax, cr0
    and eax, 0xFFFFFFFB
    or eax, 0x80000003
    mov cr0, eax
    lgdt [pointer]
    ljmp 8, offset long
.code64
long:
    mov ax, 16
    mov ds, ax
    mov es, ax
    mov ss, ax
    mov eax, 0x1350000
    jmp rax
.data
.balign 8
gdt: .quad 0, 0x00AF9A000000FFFF, 0x00CF92000000FFFF
pointer: .word 23
    .long gdt
.bss
.balign 4096
pml4: .skip 4096
pdpt: .skip 4096
pd: .skip 4096
