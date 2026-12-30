# K1.4 and K1.5 · What one PMP entry can express

[Requirement](steps/01-memory.md) · [Regions](k1-regions.md) · [Machine profile](k02-profile.md#target-qualification-checklist) · [Contract v0.5.1](contract.md)

One specification for the second checkpoint of stage K1. A PMP entry is an address register and a configuration byte. K1.4 checks the region that the address register has to describe, and K1.5 the byte. **There is no kernel code, encoder, register write or machine step in it.** The encoder is K1.6 and linked code starts at K1.8.

## Claim

1. **K1.4, regions.** The check accepts a region exactly if one NAPOT entry of the pinned model matches the bytes of this region and no others, for some register value that a write keeps. Nothing is rounded, outwards or inwards.
2. **Layouts that `Fits`.** Every window of every such layout passes this check.
3. **K1.5, rights.** The check accepts exactly four configuration bytes: OFF, R, RW and RX. For every role and every part of a layout, one of the four gives in the model exactly the rights of the shared table `authorised`, and each of the four is needed for some role and part. None gives both write and execute.

Both checks are functions that compute, for the encoder of K1.6 and the layout checker of K2.3. Both accept everything that they should, so a check that always says no does not meet the claim.

## Files

| File in `proof/k1` | Content | Imports |
| --- | --- | --- |
| `Napot.v` | What a NAPOT entry of the model matches, for every value that a write can keep. General results without a check | `Shared.v` |
| `Representable.v` | K1.4 | `Address.v`, `Region.v`, `Napot.v`, `Shared.v` |
| `Rights.v` | K1.5 | `Napot.v`, `Representable.v`, `Shared.v` |

`window_any` in `proof/k12/Guard.v` proves the match for one window of 4 KiB. `Napot.v` is the second use of that result and proves it for every size. The K0 file stays as it is. Regions are the `Extent`s that pass [`is_region`](k1-regions.md#k12--regions). There is no new type.

## K1.4 · Regions of one entry

### What "exactly representable" means

The definition uses the model's functions and no formula of ours.

```coq
Definition napot_mode (c : mword 8) : Prop := pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c) = NAPOT.
Definition value_kept (v : mword 64) : Prop := forall old, pmpWriteAddr false false old v = v.
Definition Describes (v : mword 64) (e : Extent) : Prop :=
  forall c p width previous, napot_mode c -> 0 < Z.to_N (uint width) -> exists answer,
    pmpMatchAddr p width c v previous = Interface.Ret answer /\
    (answer = PMP_Match <-> forall j, j < Z.to_N (uint width) -> in_extent e (address_value p + j)) /\
    (answer = PMP_NoMatch <-> forall j, j < Z.to_N (uint width) -> ~ in_extent e (address_value p + j)).
```

`Describes v e` says: whatever the rights in the byte `c` are, and for every address and every width of at least one byte, the entry matches if all bytes of the access are in `e`, and does not match if none is. The model's third answer, `PMP_PartialMatch`, is then left for an access that has some bytes in `e` and some not. The addresses are all 2^64 values of the model's type, also those that are no physical address.

`value_kept v` says that a write of `v` leaves `v` in the register, if neither the entry itself nor a locked TOR entry after it locks the register. That neither does is for K1.8 to require. In the model, `value_kept v` holds exactly for the values below 2^54 (`kept_exact`). The model's check does not use the register itself but what `pmpReadAddrReg` returns for it. With the model's grain of 4 bytes this is the stored value (`read_unmasked`).

### The check

```coq
Definition representable_region (e : Extent) : bool :=
  is_region e && (8 <=? extent_size e) && (extent_size e =? 2 ^ N.log2 (extent_size e)) &&
  (extent_start e mod extent_size e =? 0).
```

| Theorem | Statement |
| --- | --- |
| `representable_exact` | `representable_region e = true <-> is_region e = true /\ exists v, value_kept v /\ Describes v e`, for every `e` |
| `window_representable` | If `Fits f L` and `is_window p = true`, then `representable_region (place_of L p) = true` |
| `napot_range` | The general result in `Napot.v`. For all natural numbers `q` and `k`, the register value `q * 2^(k+1) + 2^k - 1` makes a NAPOT entry match by the model's `pmpRangeMatch` from `q * 2^(k+3)` to `(q+1) * 2^(k+3)`, if this value is below 2^64 − 1 |
| `block_exists` | Every natural number has this form, so `napot_range` covers every value that a write keeps |

**The line to K1.6.** K1.4 says that a value exists. The proof names it, as a number without a width. The function that computes it with 64-bit shifts and masks, and the proof that none of them loses a bit, are K1.6.

**The smallest region** has 8 bytes. The grain is 4 bytes, and the ISA has a mode of its own for a region of 4, NA4. The [contract](contract.md#machine-and-trust-boundary) allows NAPOT only and `Fits` asks for at least 8 bytes in a window, so the check refuses 4 bytes.

**The largest region** is the whole address space, [0, 2^56), with the value 2^53 − 1. The check needs no constant for it, because `is_region` has the bound. A write also keeps 2^54 − 1, but in the model this value describes [0, 2^57). These are more bytes than there are addresses, so it is no region. That is why the theorem has `is_region` on its right side. `largest_values` proves both.

**Parts that are no window** need no entry, because no role has rights to them. `Fits` does not ask that they pass the check.

### Why one grain matters

Take 4 KiB at 0x80001004, which is one grain past an aligned address. No value that a write keeps describes it. Here are two ways in which an encoder could go wrong with it. `misaligned_values` proves what each value describes.

| How the encoder puts in the nine low ones for 4 KiB | Value | What the entry matches |
| --- | --- | --- |
| Sets them in 0x20000401, the word number of the start | 0x200005ff | [0x80001000, 0x80002000). The 4 bytes in front of the region are open too, and its last 4 are missing |
| Adds them to this word number | 0x20000600 | The 8 bytes from 0x80001800 on |

## K1.5 · Rights of one entry

### The check

The input is the model's own configuration byte, so a wrong record can be written down and refused.

```coq
Definition legal_config (c : mword 8) : bool :=
  let has := Z.testbit (bv_unsigned c) in
  let read := has 0 in
  let write := has 1 in
  let execute := has 2 in
  negb (has 7) && negb (has 6) && negb (has 5) &&
  match pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c) with
  | OFF => negb (read || write || execute)
  | NAPOT => read && negb (write && execute)
  | TOR | NA4 => false
  end.
```

The rights come from `authorised` in `Shared.v`. There is no second table. `config_for r p` is the byte for the entry of part `p` while role `r` runs.

```coq
Definition config_for (r : Role) (p : Part) : mword 8 :=
  let may op := authorised r op (object_of p) in
  let read := may ReadOp in
  let write := may WriteOp in
  let execute := may ExecuteOp in
  Z_to_bv 8 (if read || write || execute then 0x18 + Z.b2z read + 2 * Z.b2z write + 4 * Z.b2z execute else 0).
Definition access_of (op : AccessKind) : MemoryAccessType mem_payload :=
  match op with ReadOp => Load Data | WriteOp => Store Data | ExecuteOp => InstructionFetch tt end.
```

| Theorem | Statement |
| --- | --- |
| `legal_exact` | `legal_config c = true` exactly if `c` is 0x00, 0x19, 0x1b or 0x1d. For all 256 bytes |
| `config_rights` | `pmpCheckRWX (config_for r p) (access_of op) = Interface.Ret (authorised r op (object_of p))`, for every role, kind of access and part |
| `legal_needed` | `legal_config c = true <-> exists r p, config_for r p = c`. So each accepted byte has the rights that some role has to some part, and no byte is refused that is needed |
| `legal_relation` | For every accepted byte, in the model's own answers: write implies read, execute implies read, and never both write and execute |
| `legal_mode` | Every accepted byte is unlocked, and it is 0x00 or its mode is NAPOT, so K1.4 applies to it |
| `needed_entry` | If `Fits f L`, then for every role and part `config_for r p` is 0x00, or its mode is NAPOT and the part passes the check of K1.4 |

**The part called `Scratch` belongs to the kernel,** and no role has rights to it. The private scratch memory of S in the [contract's table](contract.md#allowed-authority-after-release) is `DataPart RoleS`. The control of this row asks about that one.

**Which kinds of access.** `Load Data`, `Store Data` and `InstructionFetch tt`. These are the ones that RV64I instructions make. `pmpCheckRWX` also answers for atomics, vectors, page tables, shadow stacks, cache operations and the hypervisor's loads that also need the execute right. The [profile](k02-profile.md#required-machine) has none of these, and nothing here is about them.

### What the ISA reserves, and what only we refuse

| Byte | Meaning | Who excludes it | What a write to an unlocked entry of the model stores |
| --- | --- | --- | --- |
| 0x1a | Write without read | The ISA reserves it | 0x18, without a sign |
| 0x7d | RX with bits 5 and 6 set | The ISA has only zeros there | 0x1d, without a sign |
| 0x1f | Read, write and execute | Only we | 0x1f |
| 0x1c | Execute only | Only we. No role needs it. [K0.9](k09-spec.md) used it, and it is legal for the machine | 0x1c |
| 0x0b | RW, mode TOR | Only we | 0x0b |
| 0x13 | RW, mode NA4 | Only we | 0x13 |
| 0x9b | RW, locked | Only we | 0x9b |

`stored_examples` evaluates the last column. For write without read, the ISA lets the hardware choose which legal rights it stores instead. The model takes all three away, and a board may do something else. For bits 5 and 6 the ISA has no value but zero, and the model clears them on a write to an unlocked entry. The other five bytes would be stored and obeyed, so nothing but our check stops them. `legal_stored`: a write to an unlocked entry stores every accepted byte unchanged.

### What such an entry does not do

* **It does not protect the kernel from itself.** The rights of an unlocked entry do not limit an access with Machine privilege that it matches as a whole. But the entry is not without effect there: if it is the first one that matches a byte of an access, and it does not match all of them, the access faults at any privilege. And a kernel load or store counts as one with User privilege while MPRV is set and MPP is User.
* **OFF gives no right because the entry matches no access.** `off_unmatched` proves this for every byte with mode OFF, every address, width and register value. That User mode is refused where no entry matches is a statement about all 16 entries together. K0.9 proves it in its fixture for one window, and only for data loads, data stores and fetches of four bytes at aligned addresses in RAM (`checks` in `proof/k09/Access.v`). K1.9 has to prove it for a whole one.
* **The check does not know the part.** RW is an accepted byte, and it would be wrong for the store. `config_for` says which byte is right. That the kernel installs that one is K1.9 and K1.10, and that a manifest asks for nothing else is K2.4.

## Controls

`Representable.v` and `Rights.v` each have one table of cases with fixed answers, before their general theorems. A control changes one definition in a disposable copy. Rocq then has to reject the table, with exactly the answers below, and nothing before it. The files of K1 after the rejected one are left out.

**`representable_answers`** asks `representable_region`.

| | Start | Size | Fixed | `shifted` | `uneven` | `small` | `oversized` | `strict` |
| ---: | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | `ram_base` | 8 | yes | same | same | same | same | **no** |
| 2 | `ram_base` | 4096 | yes | same | same | same | same | same |
| 3 | 2^56 − 4096 | 4096 | yes | same | same | same | same | same |
| 4 | 0 | 2^56 | yes | same | same | same | same | same |
| 5 | `ram_base` + 4100 | 4096 | no | **yes** | same | same | same | same |
| 6 | `ram_base` + 2048 | 4096 | no | **yes** | same | same | same | same |
| 7 | `ram_base` | 4 | no | same | same | **yes** | same | same |
| 8 | `ram_base` + 4096 | 12288 | no | same | **yes** | same | same | same |
| 9 | 0 | 2^57 | no | same | same | same | **yes** | same |

Case 5 is the row's control, 0x80001004. The start of case 8 is a multiple of its size.

* `shifted`: `(extent_start e mod extent_size e =? 0)` becomes `true`.
* `uneven`: `(extent_size e =? 2 ^ N.log2 (extent_size e))` becomes `true`.
* `small`: `(8 <=? extent_size e)` becomes `(4 <=? extent_size e)`.
* `oversized`: without `is_region e &&`.
* `strict`: `(8 <=? extent_size e)` becomes `(8 <? extent_size e)`. This check is too strict.

**`config_answers`** is a pair. Its first list asks `legal_config`.

| Byte | 0x00 | 0x19 | 0x1b | 0x1d | 0x1f | 0x1a | 0x1c | 0x18 | 0x9b | 0x3b | 0x5b | 0x0b | 0x13 | 0x01 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Fixed | yes | yes | yes | yes | no | no | no | no | no | no | no | no | no | no |

Its second list has the number of `config_for`, for these roles and parts.

| Role and part | S, its data | S, the store | A, its code | A, the data of B | S, `Scratch` |
| --- | --- | --- | --- | --- | --- |
| Fixed | 0x1b | 0x19 | 0x1d | 0 | 0 |

Each control changes one answer.

| Control | Change | Answer |
| --- | --- | --- |
| `executable` | `read && negb (write && execute)` becomes `read` | 0x1f, which is RW scratch with execute added: **yes** |
| `writeonly` | `read && negb` becomes `(read \|\| write) && negb` | 0x1a, write without read: **yes** |
| `locked` | Without `negb (has 7) &&` | 0x9b: **yes** |
| `readonly` | `negb (write && execute)` becomes `xorb write execute` | 0x19: **no**. This check is too strict, and S could not get its store |
| `overgrant` | In `config_for`, `may ExecuteOp in` becomes `may ExecuteOp \|\| may WriteOp in` | S and its data: **0x1f** |

The message is `Unable to unify "[fixed answers]" with "[changed answers]"` at the `reflexivity` of the table. The tool compares it in full, with the line.

## Checks

`tools/proofs.py` compiles the new files with the others and keeps its audit. No theorem here may use an axiom or a function that the model leaves undefined. `tools/k1_verify.py` runs all trials of the stage, now with the ten new controls. The recheck of all machine proofs in one file is due at the end of K1. Until then the verifier compares the new names with those of the other proofs and of the model.

## What stays trusted or open

* **The definitions.** A wrong one gives a correct theorem about the wrong thing.
* **The pinned model.** Its matching, its write and its rights check are those of the generated Sail text. Whether a processor does the same is open.
* **The board.** The grain, the number of usable entries, and what it stores for a byte that the ISA excludes. With a grain of 16 bytes or more, hardware would round the smallest regions that this check accepts. The [target check](k02-profile.md#target-qualification-checklist) of the PMP stays open.
* **How the checks are run on a host.** K2.3 decides that. An answer computed outside Rocq is trusted as such.
* **Whole windows.** Priority between entries, accesses across a boundary and the default for no match are K1.9.
