ENTRY(_start)
PHDRS {
    machine PT_LOAD FLAGS(5); /* R X */
    user PT_LOAD FLAGS(5);    /* R X */
}
SECTIONS {
    .text 0x87dfe000 : { *(.text) } :machine
    .user 0x87dff000 : { *(.user) } :user
    .tail (NOLOAD) : { *(.tail) } :user
    /DISCARD/ : { *(.comment .riscv.attributes) }
}
