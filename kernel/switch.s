# Install a whole PMP window. The specification is docs/k1-switch.md.
# a0 to a7 hold the encoded addresses, t0 the eight configuration bytes and ra the return address.
# t2 is overwritten. It returns only if slots 0 to 7 hold these values and slots 8 to 15 are off.
.text
.balign 4
.globl switch_window
switch_window:
    csrrw zero, pmpcfg0, zero   # slots 0 to 7 off
    csrrw zero, pmpcfg2, zero   # slots 8 to 15 off
    csrrw zero, pmpaddr0, a0    # all eight addresses, also for slots that stay off, then the bytes
    csrrw zero, pmpaddr1, a1
    csrrw zero, pmpaddr2, a2
    csrrw zero, pmpaddr3, a3
    csrrw zero, pmpaddr4, a4
    csrrw zero, pmpaddr5, a5
    csrrw zero, pmpaddr6, a6
    csrrw zero, pmpaddr7, a7
    csrrw zero, pmpcfg0, t0
    csrrs t2, pmpcfg0, zero     # read everything back
    bne t2, t0, fail
    csrrs t2, pmpcfg2, zero
    bne t2, zero, fail
    csrrs t2, pmpaddr0, zero
    bne t2, a0, fail
    csrrs t2, pmpaddr1, zero
    bne t2, a1, fail
    csrrs t2, pmpaddr2, zero
    bne t2, a2, fail
    csrrs t2, pmpaddr3, zero
    bne t2, a3, fail
    csrrs t2, pmpaddr4, zero
    bne t2, a4, fail
    csrrs t2, pmpaddr5, zero
    bne t2, a5, fail
    csrrs t2, pmpaddr6, zero
    bne t2, a6, fail
    csrrs t2, pmpaddr7, zero
    bne t2, a7, fail
    jalr zero, 0(ra)
fail:                           # stay here, in Machine mode with interrupts masked, if this word can be fetched
    jal zero, fail
