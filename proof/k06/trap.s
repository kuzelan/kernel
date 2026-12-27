.text
.balign 4
.globl _start
_start:
    mret
    csrrw x0, mscratch, x5

.section .user,"ax",@progbits
.balign 4
    addi x5, x0, 42
    ecall

.section .tail,"ax",@nobits
    .zero 4088
