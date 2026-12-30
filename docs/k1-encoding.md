# K1.6 and K1.7 · Register values for one entry, and what they mean

[Requirement](steps/01-memory.md) · [Regions](k1-regions.md) · [What one entry can express](k1-entries.md) · [Machine profile](k02-profile.md#target-qualification-checklist) · [Contract v0.5.1](contract.md)

One specification for the third checkpoint of stage K1. K1.6 computes the value for the address register of a PMP entry, and takes the configuration byte from K1.5. K1.7 goes the other way: it takes any values of these two registers and reads them as off, as a region with rights, or as refused, and it compares all entries with what was asked for. Together they let later steps notice registers that hold something else than the kernel asked for. **There is no kernel code, register access or machine step in it.** Linked code starts at K1.8.

## Claim

1. **K1.6, the encoder.** It gives a region the value `v` exactly if a write keeps `v` and a NAPOT entry with `v` matches in the pinned model the bytes of this region and no others. So every region that [K1.4](k1-entries.md#k14--regions-of-one-entry) accepts has its one value, computed with 64-bit operations, and any other region has none. Nothing is rounded.
2. **K1.7, the decoder.** For every configuration byte and every 64-bit value it says that the entry is off, or which region it opens and for what, or it refuses. It is right and complete. What its results mean is stated with the model's own functions for the lock, the mode, the match and the rights, and with our checks of K1.2, of K1.5 and of the bits 5 and 6. It refuses an active entry with another mode than NAPOT, with rights that K1.5 refuses or with a value that describes no region. It also refuses every lock and every byte with bit 5 or 6.
3. **K1.7, after a write.** What the model stores for an encoded region and the byte of a role and a part, in an entry that nothing locks, decodes to what the shared table `authorised` gives this role. If it gives a right, that is this region with exactly its rights. If it gives none, the entry is off.
4. **K1.7, the comparison.** For a list of at most 16 settings it accepts the registers exactly if each of the first 16 entries means what was asked of it. One more active entry among these makes it fail. A longer list always fails.

All these functions compute. The encoder, the decoder and the comparison also accept everything that they should, so one that always refuses does not meet the claim.

## Files

| File in `proof/k1` | Content | Imports |
| --- | --- | --- |
| `Blocks.v` | Facts about numbers for both steps. No encoder or decoder | `Address.v`, `Region.v`, `Napot.v`, `Representable.v`, `Shared.v` |
| `Encoder.v` | K1.6 | `Blocks.v`, `Rights.v`, those of `Blocks.v` |
| `Decoder.v` | K1.7, one entry | `Blocks.v`, `Rights.v`, those of `Blocks.v` without `Address.v` |
| `Slots.v` | K1.7, which entries the model's check of an access uses | `Rights.v` |
| `Readback.v` | K1.7, the write and the comparison | `Encoder.v`, `Decoder.v`, `Blocks.v`, `Representable.v`, `Rights.v`, `Shared.v` |

**The files of K1.1 to K1.5 stay as they are.** The proof of `representable_exact` has two facts inside it that are needed again: every region that the check accepts is a block of 2^(k+3) bytes, and a value describes only the block that has this value. `Blocks.v` states them as `region_block` and `described_block`.

## K1.6 · The encoder

```coq
Definition address_bits (start size : mword 64) : mword 64 :=
  or_vec (shiftr start 2) (add_vec_int (shiftr size 3) (-1)).
Definition encode_region (e : Extent) : option (mword 64) :=
  if representable_region e then
    Some (address_bits (Z_to_bv 64 (Z.of_N (extent_start e))) (Z_to_bv 64 (Z.of_N (extent_size e))))
  else None.
```

`address_bits` has 64-bit words in and out and uses only operations for which RV64I has an instruction: two shifts to the right, an addition of −1 and an or. So kernel code can compute the same function. `encode_region` puts the check of K1.4 in front of it. There is no second check, and that of K1.4 works on numbers without a width.

| Theorem | Statement |
| --- | --- |
| `encode_exact` | `encode_region e = Some v <-> is_region e = true /\ value_kept v /\ Describes v e`, for every `e` and `v` |
| `needed_encoded` | If `Fits f L`, then for every role `r` and part `p` the byte `config_for r p` is 0x00, or its mode is NAPOT and `encode_region (place_of L p)` is a value |

`value_kept` and `Describes` are those of [K1.4](k1-entries.md#what-exactly-representable-means). They use the model's `pmpWriteAddr` and `pmpMatchAddr` and no formula of ours. So `encode_exact` also says that no bit is lost: the model compares all 64 bits of an address, and the entry matches just this region. With `representable_exact` it follows that a region has no value exactly if K1.4 refuses it.

**The configuration byte** is `config_for` of [K1.5](k1-entries.md#the-check-1). It computes and is proved there, so K1.6 adds none. It adds up at most 0x18, 1, 2 and 4, which is 31 and fits into its 8 bits. The results are 0x00, 0x19, 0x1b and 0x1d (`legal_exact`, `legal_needed`), so kernel code can take them as constants. Packing eight bytes into one configuration register is K1.8.

**Where this runs is open.** K0.9 computed one value in linked code. The rows of K1.8 to K1.12 and of K2 say that kernel code writes values into the registers, reads them back and checks installed tables. They do not say whether the host, the boot code or the switch computes these values. If the boot code does it for a layout that nobody has checked, it needs the check of K1.4 in 64-bit words too, and that belongs to the row that adds this code. Without it `address_bits` gives all ones for a size below 8. A write to an unlocked register keeps 2^54 − 1 of that, and this value describes 2^57 bytes from address 0 (`largest_values`).

**Why 64 bits matter.** Every layout that `Fits` lies below 4 GiB, and there a 32-bit shift gives the same value. The table of cases has a region near 2^56 for this reason.

## K1.7 · The decoder

### One address value

```coq
Fixpoint ones_below (p : positive) : N :=
  match p with xI rest => N.succ (ones_below rest) | xH => 1 | xO _ => 0 end.
Definition low_ones (w : N) : N := match w with 0 => 0 | N.pos p => ones_below p end.
Definition decode_region (v : mword 64) : option Extent :=
  let w := Z.to_N (bv_unsigned v) in
  let n := low_ones w in
  let e := extent (w / 2 ^ (n + 1) * 2 ^ (n + 3)) (2 ^ (n + 3)) in
  if is_region e then Some e else None.
```

This follows the table of the ISA for the mode NAPOT, in §3.7.1: with `n` ones at its low end and a zero above them, a value stands for 2^(n+3) bytes, and the bits above this zero say where. **It is independent of the encoder.** `Decoder.v` does not import `Encoder.v`, and the definitions use neither `block_value` nor `config_for`. The proofs compare it with the model.

`decode_region_exact`: `decode_region v = Some e <-> is_region e = true /\ Describes v e`, for every `v` and `e`. A board may return anything, so this is about all 2^64 values and not only about those that a write keeps. One of them needs an argument of its own, 2^64 − 1, because `napot_range` leaves it out. In the model an entry with this value matches the byte at 2^56 too, which no region has. So the decoder has to refuse it, and it does.

### One entry

```coq
Inductive Setting := Inactive | Opens (e : Extent) (read write execute : bool).
Definition decode_entry (c : mword 8) (v : mword 64) : option Setting :=
  let has i := Z.testbit (bv_unsigned c) i in
  if has 7%Z || has 6%Z || has 5%Z then None else
  match has 4%Z, has 3%Z with
  | false, false => Some Inactive
  | true, true =>
      if has 0%Z && negb (has 1%Z && has 2%Z) then
        option_map (fun e => Opens e (has 0%Z) (has 1%Z) (has 2%Z)) (decode_region v)
      else None
  | _, _ => None
  end.
```

There are three results: off, a region with its rights, and a refusal, which is `None`.

| Refused | Why |
| --- | --- |
| TOR and NA4 | They are active, and we never ask for them. To call them off could hide an open region |
| Write without read, RWX, execute only, no right | K1.5 refuses these for an active entry |
| A value that describes no region | It opens more than there are addresses, or bytes from 2^56 on |
| Bits 5 and 6 | The ISA has only zeros there |
| A lock, also on an entry that is off | An entry that is off and locked matches nothing, but no later write can change it. The [profile](k02-profile.md#reset-handoff-and-state-comparisons) names one, slot 15 with the byte 0x80, as a state that fails Entry |

**An entry that is off may hold an address or rights.** K1.10 will switch entries off and may leave their addresses. Such an entry matches no access (`off_unmatched`). Its address could still matter as the lower end of a TOR entry after it, but every TOR entry is refused.

What a setting means is stated with the model's functions:

```coq
Definition mode_of (c : mword 8) : PmpAddrMatchType := pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c).
Definition Means (c : mword 8) (v : mword 64) (s : Setting) : Prop :=
  match s with
  | Inactive => pmpLocked c = false /\ Z.land (bv_unsigned c) 0x60 = 0%Z /\ mode_of c = OFF
  | Opens e read write execute =>
      legal_config c = true /\ napot_mode c /\ is_region e = true /\ Describes v e /\
      forall op, pmpCheckRWX c (access_of op) =
        Interface.Ret (match op with ReadOp => read | WriteOp => write | ExecuteOp => execute end)
  end.
```

`decode_exact`: `decode_entry c v = Some s <-> Means c v s`, for every byte, value and setting. So the decoder refuses exactly the pairs that have no setting. `legal_config` is the check of K1.5. The decoder reads the bits itself and does not call it.

### After a write

```coq
Definition setting_for (r : Role) (p : Part) (e : Extent) : Setting :=
  let may op := authorised r op (object_of p) in
  if may ReadOp || may WriteOp || may ExecuteOp then Opens e (may ReadOp) (may WriteOp) (may ExecuteOp) else Inactive.
```

| Theorem | Statement |
| --- | --- |
| `written_decoded` | If `pmpLocked c = false` and `encode_region e = Some v`, then the model's `pmpWriteCfg c (config_for r p)` stores some byte, and this byte and `pmpWriteAddr (pmpLocked c) false w v` decode to `setting_for r p e`. For every old byte `c` and old address `w` |
| `decode_inverse` | `decode_region v = Some e <-> encode_region e = Some v` |

The `false` in the first one stands for "the next entry is no locked TOR entry". That this holds on a machine is for K1.8 to require. For entry 15 the model looks at entry 16, which the comparison below leaves out. The theorem is about the model's functions for one entry. The steps that access registers are K1.8.

`decode_inverse` also says that no other value decodes to `e`. So if a board returns an address that differs in any bit from the encoded one, it decodes to another region or to none.

### All 16 entries

```coq
Definition same_setting (x y : Setting) : bool :=
  match x, y with
  | Inactive, Inactive => true
  | Opens e r w x, Opens e' r' w' x' =>
      (extent_start e =? extent_start e')%N && (extent_size e =? extent_size e')%N &&
      Bool.eqb r r' && Bool.eqb w w' && Bool.eqb x x'
  | _, _ => false
  end.
Definition asked_at (asked : list Setting) (i : Z) : Setting := nth (Z.to_nat i) asked Inactive.
Definition readback_matches (asked : list Setting) (c : vec (mword 8) 64) (v : vec (mword 64) 64) : bool :=
  (Z.of_nat (length asked) <=? sys_pmp_count) &&
  forallb (fun i => match decode_entry (vec_access_dec c i) (vec_access_dec v i) with
                    | Some s => same_setting s (asked_at asked i) | None => false end)
    (map Z.of_nat (seq 0 (Z.to_nat sys_pmp_count))).
```

`c` and `v` have the types of the model's own registers, and `sys_pmp_count` is its own constant, 16. `asked` has one setting for each entry, in order. Every entry after the end of this list has to be off. A list of more than 16 fails, because the rest of it could not be compared. No registers are accepted for a list that asks for RWX or for a right that K1.5 refuses, because no byte decodes to it.

| Theorem | Statement |
| --- | --- |
| `readback_exact` | `readback_matches asked c v = true` exactly if `asked` has at most 16 settings and `Means` holds for each of the 16 entries with the setting that was asked of it |
| `later_unused` | Take two states of the registers that agree in the first 16 entries. For every address, width and privilege, and for a data load, a data store and an instruction fetch, the model's `pmpCheck` has an answer in both, and it is the same |

The model has registers for 64 entries. `later_unused` is the reason why the comparison may stop after 16. It does not say what the answer is. It is about accesses and not about writes: a locked TOR entry 16 could still block a write to the address of entry 15.

**The comparison is about settings, and not about every bit.** It accepts an old address in an entry that is off, but no lock and no byte with bit 5 or 6, although such an entry matches nothing either. So it does not replace the check at boot that all registers hold zeros, which K2.6 needs.

**What a list of settings allows for an access is K1.9.** That needs the priority between entries, no match and accesses across a boundary. Nothing here is about them.

### A coarser grain

The model has a grain of 4 bytes, and another one would be another model. So a board with a coarser grain is not a case of the theorems about the model. But the decoder takes any value, also one that such a board returns. The ISA says in §3.7.1 what that is: with a grain of 2^(G+2) bytes and G of at least 2, the low G − 1 bits of the address read as ones while the mode is NAPOT.

Take a grain of 16 bytes and a request for 8 bytes at 0x80000000. The encoder gives 0x20000000. The board returns 0x20000001, which is 16 bytes at 0x80000000, and the comparison refuses it. A request for 4 KiB shows nothing here. It reads back changed only if the grain is above 4 KiB.

**For K1.8: an address says something only after the byte is written.** With a coarser grain the low G bits of an address read as zeros while its entry is off. So the same register can read differently before and after its entry is switched on.

## Controls

`Encoder.v`, `Decoder.v` and `Readback.v` each have one table of cases with fixed answers, before their general theorems. A control changes one definition in a disposable copy. Rocq then has to reject the table, with exactly the answers below, and nothing before it. The files of K1 after the rejected one are left out.

**`encoder_answers`** has for each region the value and then, for a load of one byte in the model, whether an entry with this value matches: the byte before the region, its first, its last and the byte after it. "Yes" means that it matches. There is no byte before 0, so the fourth region has three answers. The byte after the last page is 2^56. That is no physical address, but the model has an answer for it.

| | Start | Size | Value | Before | First | Last | After |
| ---: | --- | --- | --- | --- | --- | --- | --- |
| 1 | `ram_base` | 8 | 0x20000000 | no | yes | yes | no |
| 2 | `ram_base` | 4096 | 0x200001ff | no | yes | yes | no |
| 3 | 2^56 − 4096 | 4096 | 2^54 − 513 | no | yes | yes | no |
| 4 | 0 | 2^56 | 2^53 − 1 | | yes | yes | no |
| 5 | `ram_base` + 4100 | 4096 | none | | | | |
| 6 | `ram_base` | 4 | none | | | | |
| 7 | 2^56 + `ram_base` | 4096 | none | | | | |

A write would drop the bit 2^56 of case 7 without a sign.

| Control | Change | Answers that change |
| --- | --- | --- |
| `flipped` | One bit: `add_vec_int (shiftr size 3) (-1)` becomes `xor_vec (add_vec_int (shiftr size 3) (-1)) (Z_to_bv 64 1)` | 1: 0x20000001, after **yes**. 2: 0x200001fe, first and last **no**. 3: 2^54 − 514, first and last **no**. 4: 2^53 − 2, first and last **no** |
| `doubled` | Low ones for twice the size: `shiftr size 3` becomes `shiftr size 2` | 1: 0x20000001, after **yes**. 2: 0x200003ff, after **yes**. 3: 2^54 − 1, before and after **yes**. 4: 2^54 − 1, after **yes** |
| `narrow` | A shift of 32 bits: `shiftr start 2` becomes `shiftr (and_vec start (Z_to_bv 64 0xffffffff)) 2` | 3: 0x3ffffdff, first and last **no** |
| `capped` | `representable_region e` becomes `representable_region e && (extent_size e <? address_space)` | 4: **none**. This encoder is too strict |

`flipped` is the row's control. In case 1 the region grows to 16 bytes. In case 2 it shrinks to 8 bytes, at 0x800007f8, so both ends of the 4 KiB are outside.

**`decoder_answers`** asks `decode_entry`. P stands for 0x200001ff, the value for 4 KiB at 0x80000000.

| | Byte | Address | Fixed | `hidden` | `zeroed` |
| ---: | --- | --- | --- | --- | --- |
| 1 | 0x19 | 0x20000000 | 8 bytes at 0x80000000, R | same | same |
| 2 | 0x1b | P | 4 KiB at 0x80000000, RW | same | same |
| 3 | 0x1d | 2^54 − 513 | 4 KiB at 2^56 − 4096, RX | same | same |
| 4 | 0x1b | 2^53 − 1 | 2^56 bytes at 0, RW | same | same |
| 5 | 0x1b | 0x20000001 | 16 bytes at 0x80000000, RW | same | same |
| 6 | 0x00 | 0 | off | same | same |
| 7 | 0x00 | P | off | same | **refused** |
| 8 | 0x03 | P | off | same | **refused** |
| 9 | 0x0b, TOR | P | refused | **off** | same |
| 10 | 0x13, NA4 | P | refused | **off** | same |
| 11 | 0x1f, RWX | P | refused | same | same |
| 12 | 0x1a, write without read | P | refused | same | same |
| 13 | 0x1c, execute only | P | refused | same | same |
| 14 | 0x9b, locked | P | refused | same | same |
| 15 | 0x80, off and locked | 0 | refused | same | same |
| 16 | 0x20, off with bit 5 | 0 | refused | same | same |
| 17 | 0x5b, bit 6 | P | refused | same | same |
| 18 | 0x1b | 2^54 − 1 | refused | same | same |
| 19 | 0x1b | 2^54 + P | refused | same | same |
| 20 | 0x1b | 2^64 − 1 | refused | same | same |

* `hidden`: TOR and NA4 count as off. The last case of the `match`, `| _, _ => None`, becomes `| _, _ => Some Inactive`.
* `zeroed`: an entry that is off has to have the address 0. `| false, false => Some Inactive` becomes `| false, false => if (bv_unsigned v =? 0)%Z then Some Inactive else None`. This decoder is too strict.

**`readback_answers`** asks `readback_matches`. Except in cases 3 and 13, it asks for two settings: entry 0 opens 8 bytes at 0x80000000 for RW, and entry 1 opens 4 KiB at 0x80001000 for RX. "As asked" means the bytes 0x1b and 0x1d with the addresses 0x20000000 and 0x200005ff in these two entries. All other entries hold zeros.

| | The registers | Fixed | `grained` | `extra` |
| ---: | --- | --- | --- | --- |
| 1 | As asked | yes | same | same |
| 2 | As asked, and entry 2 is off with the byte 0x03 and the address P | yes | same | same |
| 3 | All zeros, and nothing is asked | yes | same | same |
| 4 | As asked, and entry 16 is active with RWX. The model's check of a load, a store or a fetch never uses it | yes | same | same |
| 5 | As asked, but the address of entry 0 is 0x20000001, as with a grain of 16 bytes | no | **yes** | same |
| 6 | As asked, and entry 15 opens the 4 KiB of P for R | no | same | **yes** |
| 7 | As asked, and entry 15 has the byte 0x0b, TOR, and the address P | no | same | **yes** |
| 8 | As asked, and entry 15 has the byte 0x80, off and locked | no | same | **yes** |
| 9 | As asked, but entry 1 is off | no | same | same |
| 10 | As asked, but entry 0 has the byte 0x19, R | no | same | same |
| 11 | As asked, but the address of entry 0 is 0x20000002, which is 8 bytes at 0x80000008 | no | same | same |
| 12 | The two entries in the other order | no | same | same |
| 13 | All zeros, and 17 times `Inactive` is asked | no | same | same |

* `grained`: `same_setting` does not compare the sizes. `(extent_size e =? extent_size e')%N` becomes `true`. So it accepts a region with the right start that the grain has made larger.
* `extra`: only the entries that were asked for are compared. `(seq 0 (Z.to_nat sys_pmp_count))` becomes `(seq 0 (length asked))`.

These two are the row's controls: a different grain, and an extra entry that is left on.

The message is `Unable to unify "[fixed answers]" with "[changed answers]"` at the `reflexivity` of the table. The tool compares it in full, with the line.

## Checks

`tools/proofs.py` compiles the new files with the others and keeps its audit. No theorem here may use an axiom or a function that the model leaves undefined. `tools/k1_verify.py` runs all trials of the stage, now with the eight new controls. The recheck of all machine proofs in one file is due at the end of K1. Until then the verifier compares the new names with those of the other proofs and of the model.

## What stays trusted or open

* **The definitions.** A wrong one gives a correct theorem about the wrong thing.
* **The pinned model.** Its match, its writes, its rights check and the order in which it goes through the entries are those of the generated Sail text. Whether a processor does the same is open.
* **The board.** The grain, the number of entries, and what it does with a value. A board that rounds a region and does not show it when the register is read is not caught by any of this. The [target check](k02-profile.md#target-qualification-checklist) of the PMP stays open.
* **How the functions are run.** An answer that is computed outside Rocq is trusted as such, until a later row proves the code that computes it.
* **Reading and writing registers.** The instructions, the packing of the bytes, the order of the writes and the fences are K1.8 and K1.10.
* **Whole windows** are K1.9.
