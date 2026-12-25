ENTRY(_start)
PHDRS {
    code PT_LOAD FLAGS(5); /* R X */
}
SECTIONS {
    .text 0x80000000 : { *(.text) } :code
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
