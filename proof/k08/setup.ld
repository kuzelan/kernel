ENTRY(_start)
PHDRS { setup PT_LOAD FLAGS(5); /* R X */ }
SECTIONS {
    .text 0x80100000 : { *(.text) } :setup
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
