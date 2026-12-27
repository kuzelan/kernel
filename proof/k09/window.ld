ENTRY(_start)
PHDRS {
    machine PT_LOAD FLAGS(5); /* R X */
    user PT_LOAD FLAGS(5);    /* R X */
}
SECTIONS {
    .text 0x80000000 : { *(.text) } :machine
    .user 0x80001000 : { *(.user) } :user
    .tail (NOLOAD) : { *(.tail) } :user
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
