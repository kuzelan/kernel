# Program one slot of the PMP, here slot 1. The specification is docs/k1-slot.md.
#
# a0 has the value for the address register, a1 the configuration byte with zeros above it, ra the return address.
# t0, t1 and t2 are overwritten. It returns only if the slot holds this byte and this address.
.text
.balign 4
.globl program_slot1
program_slot1:
    addi t0, zero, 255
    slli t0, t0, 8              # the byte of this slot in pmpcfg0
    slli t1, a1, 8              # its new value there
    csrrc zero, pmpcfg0, t0     # off, before the address changes
    csrrw zero, pmpaddr1, a0
    csrrs zero, pmpcfg0, t1     # the new byte, with the new address in place
    csrrs t2, pmpcfg0, zero     # read both registers back
    and t2, t2, t0
    bne t2, t1, fail
    csrrs t2, pmpaddr1, zero
    bne t2, a0, fail
    jalr zero, 0(ra)
fail:                           # stay here, in Machine mode with interrupts masked
    jal zero, fail
