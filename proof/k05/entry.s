.text
.balign 4
.globl _start
_start:
    mret
    nop

.section .user,"ax",@progbits
.balign 4
    addi x5, x0, 42

.section .tail,"ax",@nobits
    .zero 4092
