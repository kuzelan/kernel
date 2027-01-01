# Commit a role's PMP window. The entry conditions are in docs/k1-commit.md.
# In Machine mode with MIE clear and the slots unlocked, give t0 the number (1 A, 2 B, 3 S),
# a0 to a7 the encoded addresses and ra a four-byte aligned return address.
# Returns with the checked window and its number in mscratch. Other numbers stop before any PMP write.
# Changes ra, t0 to t3, mscratch, mtvec and the PMP registers. Needs no stack or data.
.text
.balign 4
.globl commit_window
commit_window:
    csrrw zero, mscratch, zero   # no window committed
    auipc t1, 0
    addi t1, t1, 80              # stop is 80 bytes past the auipc
    csrrw zero, mtvec, t1        # leave this vector in place, even on return
    addi t1, ra, 0
    lui t2, 2
    addi t2, t2, -1251           # A uses slots 0 and 1
    addi t3, zero, 1
    beq t0, t3, go
    slli t2, t2, 16              # B uses slots 2 and 3
    addi t3, zero, 2
    beq t0, t3, go
    lui t2, 0x19192
    addi t2, t2, -1251
    slli t2, t2, 32              # S uses slots 4 to 7
    addi t3, zero, 3
    bne t0, t3, stop
go:
    addi t0, t2, 0
    jal ra, .Lswitch
    csrrw zero, mscratch, t3     # commit only after all ten comparisons
    jalr zero, 0(t1)
stop:
    jal zero, stop
.Lswitch:
.include "switch.s"
