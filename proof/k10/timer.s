.text
.balign 4
.globl _start
_start:
    mret
    csrrw x5, mscratch, x5
    csrrs x5, mcause, x0
    blt x5, x0, timer
    csrrs x5, mepc, x0
    addi x5, x5, 4
    csrrw x0, mepc, x5
    addi x10, x0, 0x123
    jal x0, restore
timer:
    lui x5, 0x2004
    sd x5, 0(x5)
restore:
    csrrs x5, mscratch, x0
    mret

.section .user,"ax",@progbits
.balign 4
    addi x5, x0, 42
    ecall
    auipc x11, 0
stay:
    jal x0, stay

.section .tail,"ax",@nobits
    .zero 4080
