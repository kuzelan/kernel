# Kernel code

The assembly source of the kernel. The programs in `proof/` that K0 linked were fixtures for single claims and are no part of it.

Each instruction that a linked file contains has one row here. Its last column has the name of the theorem that covers it, or says that it is not covered. `./dev coverage` counts these rows for the table in the [overview](../README.md#coverage). It counts a theorem only when the record of its step is finished. A test compares the rows with the words of the linked files and looks up the theorems.

## `slot.s`

The routine programs slot 1 of the PMP, reads it back and returns only if the slot holds what was asked for. [The specification](../docs/k1-slot.md) has its contract. No kernel image contains it yet, and nothing calls it.

| Step | Offset | Word | Instruction | Theorem |
| --- | ---: | --- | --- | --- |
| K1.8 | 0 | `0ff00293` | `addi t0, zero, 255` | `slot_programmed` |
| K1.8 | 4 | `00829293` | `slli t0, t0, 8` | `slot_programmed` |
| K1.8 | 8 | `00859313` | `slli t1, a1, 8` | `slot_programmed` |
| K1.8 | 12 | `3a02b073` | `csrrc zero, pmpcfg0, t0` | `slot_programmed` |
| K1.8 | 16 | `3b151073` | `csrrw zero, pmpaddr1, a0` | `slot_programmed` |
| K1.8 | 20 | `3a032073` | `csrrs zero, pmpcfg0, t1` | `slot_programmed` |
| K1.8 | 24 | `3a0023f3` | `csrrs t2, pmpcfg0, zero` | `check_exact` |
| K1.8 | 28 | `0053f3b3` | `and t2, t2, t0` | `check_exact` |
| K1.8 | 32 | `00639863` | `bne t2, t1, fail` | `check_exact` |
| K1.8 | 36 | `3b1023f3` | `csrrs t2, pmpaddr1, zero` | `check_exact` |
| K1.8 | 40 | `00a39463` | `bne t2, a0, fail` | `check_exact` |
| K1.8 | 44 | `00008067` | `jalr zero, 0(ra)` | `slot_programmed` |
| K1.8 | 48 | `0000006f` | `jal zero, fail` | `stays_stuck` |

`slot_programmed` covers the first twelve as one run, from every state that meets the entry conditions. `check_exact` covers the comparison for other contents of the PMP registers too, with both ways out of each branch.
