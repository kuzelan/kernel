.text
.balign 4
.globl _start
_start:
    mret
    csrrs x10, mepc, x0
    addi x10, x10, 4
    csrrw x0, mepc, x10
    addi x10, x0, 291
    mret

.section .user,"ax",@progbits
.balign 4
    addi x5, x0, 42
    ecall
    auipc x11, 0

.section .tail,"ax",@nobits
    .zero 4084
