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

## `switch.s`

Under its [entry conditions](../docs/k1-switch.md#entry-conditions), `switch_window` clears all 16 slots before it writes any address. It installs the requested window and checks both configuration words and all eight addresses before returning. It does not call the routine in `slot.s`. No kernel image contains it yet, and nothing calls it.

| Step | Offset | Word | Instruction | Theorem |
| --- | ---: | --- | --- | --- |
| K1.10 | 0 | `3a001073` | `csrrw zero, pmpcfg0, zero` | `switch_installs` |
| K1.10 | 4 | `3a201073` | `csrrw zero, pmpcfg2, zero` | `switch_installs` |
| K1.10 | 8 | `3b051073` | `csrrw zero, pmpaddr0, a0` | `switch_installs` |
| K1.10 | 12 | `3b159073` | `csrrw zero, pmpaddr1, a1` | `switch_installs` |
| K1.10 | 16 | `3b261073` | `csrrw zero, pmpaddr2, a2` | `switch_installs` |
| K1.10 | 20 | `3b369073` | `csrrw zero, pmpaddr3, a3` | `switch_installs` |
| K1.10 | 24 | `3b471073` | `csrrw zero, pmpaddr4, a4` | `switch_installs` |
| K1.10 | 28 | `3b579073` | `csrrw zero, pmpaddr5, a5` | `switch_installs` |
| K1.10 | 32 | `3b681073` | `csrrw zero, pmpaddr6, a6` | `switch_installs` |
| K1.10 | 36 | `3b789073` | `csrrw zero, pmpaddr7, a7` | `switch_installs` |
| K1.10 | 40 | `3a029073` | `csrrw zero, pmpcfg0, t0` | `switch_installs` |
| K1.10 | 44 | `3a0023f3` | `csrrs t2, pmpcfg0, zero` | `switch_check` |
| K1.10 | 48 | `04539863` | `bne t2, t0, fail` | `switch_check` |
| K1.10 | 52 | `3a2023f3` | `csrrs t2, pmpcfg2, zero` | `switch_check` |
| K1.10 | 56 | `04039463` | `bne t2, zero, fail` | `switch_check` |
| K1.10 | 60 | `3b0023f3` | `csrrs t2, pmpaddr0, zero` | `switch_check` |
| K1.10 | 64 | `04a39063` | `bne t2, a0, fail` | `switch_check` |
| K1.10 | 68 | `3b1023f3` | `csrrs t2, pmpaddr1, zero` | `switch_check` |
| K1.10 | 72 | `02b39c63` | `bne t2, a1, fail` | `switch_check` |
| K1.10 | 76 | `3b2023f3` | `csrrs t2, pmpaddr2, zero` | `switch_check` |
| K1.10 | 80 | `02c39863` | `bne t2, a2, fail` | `switch_check` |
| K1.10 | 84 | `3b3023f3` | `csrrs t2, pmpaddr3, zero` | `switch_check` |
| K1.10 | 88 | `02d39463` | `bne t2, a3, fail` | `switch_check` |
| K1.10 | 92 | `3b4023f3` | `csrrs t2, pmpaddr4, zero` | `switch_check` |
| K1.10 | 96 | `02e39063` | `bne t2, a4, fail` | `switch_check` |
| K1.10 | 100 | `3b5023f3` | `csrrs t2, pmpaddr5, zero` | `switch_check` |
| K1.10 | 104 | `00f39c63` | `bne t2, a5, fail` | `switch_check` |
| K1.10 | 108 | `3b6023f3` | `csrrs t2, pmpaddr6, zero` | `switch_check` |
| K1.10 | 112 | `01039863` | `bne t2, a6, fail` | `switch_check` |
| K1.10 | 116 | `3b7023f3` | `csrrs t2, pmpaddr7, zero` | `switch_check` |
| K1.10 | 120 | `01139463` | `bne t2, a7, fail` | `switch_check` |
| K1.10 | 124 | `00008067` | `jalr zero, 0(ra)` | `switch_installs` |
| K1.10 | 128 | `0000006f` | `jal zero, fail` | `stays_stuck` |

`switch_installs` covers the 32 calls through the return. From offset 44, `switch_check` allows any PMP contents if the read and branch pairs it reaches are present and fetchable. Under the [branch conditions](../docs/k1-switch.md#the-check-and-failure), `switch_branch` establishes `Stuck` at offset 128 for unequal operands.
