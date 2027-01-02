/* As the compiler's own script for such an image, with names for the bounds of
   the thread-local block, which the loader has to copy for each thread. */
SECTIONS
{
    . = 0;
    __vestra_image_start = .;
    .text : { KEEP(*(.text.boot)) *(.text*) }
    . = ALIGN(4096);
    .rodata : { *(.rodata*) }
    .rela.dyn : ALIGN(8) { __vestra_rela_start = .; *(.rela*) __vestra_rela_end = .; }
    .dynsym : ALIGN(8) { *(.dynsym) }
    .hash : ALIGN(8) { *(.hash) }
    .dynstr : { *(.dynstr) }
    . = ALIGN(4096);
    .data : { *(.data.rel.ro*) *(.data*) }
    .tdata : ALIGN(64) { root_tls_start = .; *(.tdata*) root_tls_filled = .; }
    .tbss : { *(.tbss*) . = ALIGN(64); root_tls_end = .; }
    .dynamic : ALIGN(8) { *(.dynamic) }
    .got : ALIGN(8) { *(.got*) }
    .bss : ALIGN(16) { *(.bss*) *(COMMON) }
}
