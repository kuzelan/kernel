# K1 · Protect physical memory

[Roadmap](../../ROADMAP.md) · [Step rules](../proofs.md)

**Exit criteria**

Prove that for any admissible pair of domains, the linked PMP switch routine either installs the exact target window or remains contained in M-mode. Prove that every prefix is safe to interrupt under its declared entry conditions.

Use only the relevant grant-independent [Structural premises](../contract.md#acceptance-and-existence). State the layout quantifier for each linked routine. Prove correspondence for every admitted placement, with no hidden constant base.

Use [RISC-V Machine-Level ISA 1.12 §§3.7.1–3.7.2](https://docs.riscv.org/reference/isa/v20211203/_attachments/riscv-privileged.pdf#nameddest=subsection.3.7.1) for PMP priority, partial accesses, write behaviour and synchronisation. Pin the executable semantics in K0.3 to match the [K0.2 specification baseline](../k02-profile.md#specification-baseline). An RV64 register's width does not define the physical address width. Where page-based translation is implemented, include the required full `SFENCE.VMA` after changing PMP even when running Bare.

| ID | Needs | Implement | Prove | Control |
| --- | --- | --- | --- | --- |
| K1.1 | K0.11, K0.12 | Define checked physical byte addresses and arithmetic for the selected width. | Successful conversion preserves the mathematical integer and cannot truncate high bits. | Feed one past the highest address and a high-bit alias. |
| K1.2 | K1.1 | Define nonempty half-open regions with widened exclusive ends. | Accepted regions contain precisely their declared bytes without wrap. A top-of-space end is representable in the specification. | Try zero size and a wrapping end. |
| K1.3 | K1.2 | Compare physical regions, including reserved RAM, device aliases and unused padding. | The disjointness test is equivalent to having no common physical byte after address decoding. | Distinguish touching intervals, one-byte overlap and aliased ranges. |
| K1.4 | K1.3 | Check power-of-two sizes, natural alignment, minimum PMP grain and supported maximum. | Accepted ranges are exactly representable in the chosen NAPOT subset with no rounding outwards. | Request a base one grain off the required alignment. |
| K1.5 | K1.4 | Encode RX, RW, R and OFF. Reject locks, reserved modes and excessive rights. | Every legal permission record has the required read, write and execute relation. No user region permits both write and execute. | Add execute to scratch or write without read. |
| K1.6 | K1.5 | Implement the address and configuration encoder with fixed-width arithmetic. | For each admitted region the encoded match bits describe exactly its extent. No shift or mask loses a significant address bit. | Flip one low mask bit and test both boundaries. |
| K1.7 | K1.6 | Build an independent decoder of effective register values, including forced bits and inactive entries. | Decode after a supported write gives the original region and permissions. Every accepted readback has the requested effective meaning. | Force a different grain or leave an extra entry enabled. |
| K1.8 | K1.7 | Write one linked M-mode routine to program a slot, read it back and synchronise. | From a writable unlocked slot with interrupts masked, the actual bytes establish the specified effective value or take a contained failure path. Other slots stay intact. At each failure branch prove containment directly under the minimum trusted access premise. | Change the packed register lane and detect a clobbered neighbour. Check fence ordering in the instruction trace. |
| K1.9 | K1.8 | Build a whole window for A, B and S. Include the default rule, entry priority and accesses crossing boundaries. | Effective access equals the intended per-role rights for every architecturally checked access. For split accesses, every committed part is authorised. | Introduce a higher priority overlapping entry. Check a straddling store without assuming atomic rollback. |
| K1.10 | K1.9 | Implement the linked routine to disable old windows, program the complete target, verify and synchronise. | From any supported outgoing window, success establishes exactly the target. No leftover entry grants the old subject access. | Switch S→A while retaining the store slot. |
| K1.11 | K1.10 | Add a phase marker, machine-only scratch and a contained path for failure at each write, readback or fence boundary. | For every prefix, pending interrupts cannot cause premature user entry. Unexpected machine exceptions cannot return through a partially installed window. | Start at each failure branch with its minimum preconditions. Inject failures before and after the final readback. |
| K1.12 | K1.11 | Expose one checked switch interface with explicit commit and failure outcomes. | Induct over arbitrary finite switch histories, including repeated roles and failures. Every committed window matches its subject. Failure permits no further user execution until reset. | Cycle A→S→B→A and repeat with an omitted deactivation. |

**[Checkpoints](../harness.md#checkpoints).** K1.1–K1.3 define addresses, regions and disjointness, with [one specification](../k1-regions.md). K1.4–K1.5 say which regions and rights one PMP entry can express, also with [one specification](../k1-entries.md). K1.6–K1.7 are the encoder and its independent decoder, again with [one specification](../k1-encoding.md). K2.3 waited for their merge. K1.8 is the first linked kernel routine, on its own, with [its specification](../k1-slot.md). K1.9 says what a whole window allows, also on its own, with [its specification](../k1-window.md). K1.10 installs a whole window in [one linked routine](../k1-switch.md) and is a checkpoint on its own.

* K1.11 and K1.12 are one checkpoint for the phase marker and the checked switch interface, with [one specification](../k1-commit.md). It ends the stage and includes the [recheck of all machine proofs in one file](../harness.md#recheck-in-one-file).

**[K1.8 has no fence instruction](../k1-slot.md#order-and-synchronisation).** Merging it confirms this for a profile without address translation. In place of a fence ordering, its theorem lists the PMP writes in order, off, address and byte, and has both readbacks after the last write and before the return. Its success is proved under the [entry conditions](../k1-slot.md#entry-conditions), which ask for more than the row. None of the slots 0 to 15 is locked. The seven other bytes in the same configuration register stay the same when they are written back to themselves. Without this a neighbour can change although the routine returns, as in run 8 of the specification. For slot 15, entry 16 is no locked TOR entry. The proofs of the failure need none of these three.

The window theorem constrains effective permissions. K3 links it to all actual U-mode instructions, trap paths and saved state. A diagnostic that sees the right register values once cannot discharge that link.

## What the finished stage proves and leaves open

Take a layout that fits, PMP settings without a lock, and any finite list of switches between A, B and S. Each switch that returns has installed and checked the window of the role that was asked for, and the marker names it. The [window theorem](../k1-window.md#the-window-of-a-role) says what each User PMP check then allows. A wrong number ends the list in a loop. So does an exception between two instructions, after the first four of the wrapper and at the latest before the fetch at the return address. While the memory stays the same, every call of the model's `try_step` during a switch and after a failure starts and ends in Machine mode, so no User instruction runs there.

This rests on premises that later rows have to supply. The [record of K1.11](../../evidence/K1.11.md#open) lists them.

* **[K2](02-boot.md)** provides the first state, the code at its address, the layout and the first return address. Which code encodes the eight addresses is open.
* **[K3](03-execution.md)** provides the kernel's trap handler, the saving and restoring of registers, the return to User and whole User instructions. At the first four boundaries of a switch the old trap vector still applies, and at the second to fourth `mscratch` is already zero.
* **Nothing here covers** a reset, the time that a switch takes, or real hardware.
