# Unproved test scaffolding for K0.8. It puts the hart in the state that K0.7
# starts from and jumps to the image. The linker sets the symbol image.
.text
.balign 4
.globl _start
_start:
    lla x31, image
    addi x1, x31, 4
    csrw mtvec, x1
    lui x1, 1
    add x1, x1, x31
    csrw mepc, x1
    srli x1, x1, 2
    addi x1, x1, 511
    csrw pmpaddr0, x1
    li x1, 0x1d
    csrw pmpcfg0, x1
    li x1, 0x200000000
    csrw mstatus, x1
    csrw mie, x0
    li x1, 0x8000000000000007
    csrw mcause, x1
    li x1, 1
    csrw mtval, x1
    li x1, 0x5a5aa5a55a5aa5a5
    csrw mscratch, x1
    .irp n, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30
    li x\n, \n
    .endr
    jr x31
