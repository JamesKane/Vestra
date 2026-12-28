ENTRY(_start)
SECTIONS
{
    . = 0x40080000;
    .text : { KEEP(*(.text.boot)) . = ALIGN(2048); KEEP(*(.text.vectors)) *(.text*) }
    .rodata : ALIGN(16) { *(.rodata*) }
    .data : ALIGN(16) { *(.data*) }
    .bss : ALIGN(16) { *(.bss*) *(COMMON) }
    . = ALIGN(16);
    . += 0x10000;
    __stack_top = .;
}
