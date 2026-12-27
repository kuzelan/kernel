.text
.balign 4
.globl _start
_start:
    auipc x5, 1
    srli x5, x5, 2
    addi x5, x5, 511
    csrrw x0, pmpaddr0, x5
    addi x6, x0, 0x1c
    csrrw x0, pmpcfg0, x6
    csrrs x7, pmpaddr0, x0
    csrrs x28, pmpcfg0, x0
    mret

.section .user,"ax",@progbits
.balign 4
    auipc x5, 0
    lw x10, 8(x5)
    .word 0x600dda7a

.section .tail,"ax",@nobits
    .zero 4084
