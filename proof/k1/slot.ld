/* The base is an argument of the linker. */
ENTRY(program_slot1)
PHDRS { code PT_LOAD FLAGS(5); /* R X */ }
SECTIONS {
    .text base : { *(.text) } :code
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
