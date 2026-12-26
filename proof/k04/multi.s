.text
.balign 4
.globl _start
_start:
    addi x5, x0, 42

.data
    .byte 0x11, 0x00, 0xa5, 0xff

.bss
    .zero 12
