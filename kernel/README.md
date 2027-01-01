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

Under its [entry conditions](../docs/k1-switch.md#entry-conditions), `switch_window` clears all 16 slots before it writes any address. It installs the requested window and checks both configuration words and all eight addresses before returning. It does not call the routine in `slot.s`. The wrapper below calls `switch_window`.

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

## `commit.s`

Under its [entry conditions](../docs/k1-commit.md#one-switch), `commit_window` returns for 1 (A), 2 (B) or 3 (S) with the checked window and its number in `mscratch`. A wrong number leads to `stop` with a zero marker and unchanged PMP registers. The 33 words at offset 88 are the ones listed under [switch.s](#switchs).

| Step | Offset | Word | Instruction | Theorem |
| --- | ---: | --- | --- | --- |
| K1.11 | 0 | `34001073` | `csrrw zero, mscratch, zero` | `commit_mark` |
| K1.11 | 4 | `00000317` | `auipc t1, 0` | `commit_pc` |
| K1.11 | 8 | `05030313` | `addi t1, t1, 80` | `commit_offset` |
| K1.11 | 12 | `30531073` | `csrrw zero, mtvec, t1` | `commit_vector` |
| K1.11 | 16 | `00008313` | `addi t1, ra, 0` | `commit_copy` |
| K1.11 | 20 | `000023b7` | `lui t2, 2` | `commit_upper` |
| K1.11 | 24 | `b1d38393` | `addi t2, t2, -1251` | `commit_low` |
| K1.11 | 28 | `00100e13` | `addi t3, zero, 1` | `commit_number` |
| K1.11 | 32 | `03c28263` | `beq t0, t3, go` | `commit_equal` |
| K1.11 | 36 | `01039393` | `slli t2, t2, 16` | `commit_shift` |
| K1.11 | 40 | `00200e13` | `addi t3, zero, 2` | `commit_number` |
| K1.11 | 44 | `01c28c63` | `beq t0, t3, go` | `commit_equal` |
| K1.11 | 48 | `191923b7` | `lui t2, 0x19192` | `commit_upper` |
| K1.11 | 52 | `b1d38393` | `addi t2, t2, -1251` | `commit_low` |
| K1.11 | 56 | `02039393` | `slli t2, t2, 32` | `commit_shift` |
| K1.11 | 60 | `00300e13` | `addi t3, zero, 3` | `commit_number` |
| K1.11 | 64 | `01c29a63` | `bne t0, t3, stop` | `pmp_compare` |
| K1.11 | 68 | `00038293` | `addi t0, t2, 0` | `commit_copy` |
| K1.11 | 72 | `010000ef` | `jal ra, .Lswitch` | `commit_link` |
| K1.11 | 76 | `340e1073` | `csrrw zero, mscratch, t3` | `commit_mark` |
| K1.11 | 80 | `00030067` | `jalr zero, 0(t1)` | `commit_return` |
| K1.11 | 84 | `0000006f` | `jal zero, stop` | `contained_next` |

`commit_start` reaches the call target or `stop`. After the checks, `commit_finish` covers the marker write and return. `commit_switch` joins these paths to the 32 calls of `switch_window`. The fourth call sets `mtvec` to `stop` and the wrapper leaves it there on return. From the fifth boundary through the return boundary, `contained_exception` puts the hart at `stop` on injection.

Under the [local conditions](../docs/k1-commit.md#containment), `contained_branch` covers all eleven failure branches. The failure jump of `switch.s` is at offset 216 here. At either loop, `contained_stays` covers both a jump to itself and a denied fetch that traps to `stop`.
