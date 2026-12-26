ENTRY(_start)
PHDRS {
    code PT_LOAD FLAGS(5); /* R X */
    data PT_LOAD FLAGS(6); /* R W */
}
SECTIONS {
    .text 0x80000000 : { *(.text) } :code
    .data 0x80002000 : { *(.data) } :data
    .bss (NOLOAD) : { *(.bss) } :data
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
