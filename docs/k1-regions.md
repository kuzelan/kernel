# K1.1 to K1.3 · Addresses, regions and disjointness

[Requirement](steps/01-memory.md) · [Shared definitions](k11-rocq.md) · [Machine profile](k02-profile.md#physical-map) · [Contract v0.5.1](contract.md)

One specification for the first checkpoint of stage K1. It covers definitions, three checks that compute and proofs about them. **There is no kernel code, PMP encoding or machine step in it.** Linked code starts at K1.8.

## Claim

1. **K1.1, addresses.** The conversion accepts a number exactly if it is below 2^56, the profile's limit. The address of the pinned model that it returns stands for that same number. Adding to an address gives the exact sum, or no address.
2. **K1.2, regions.** A range passes the check exactly if it has at least one byte and every byte of it has a physical address. Its bytes are then its start plus each offset below its size, and nothing else. Its end may be 2^56, which is no address.
3. **K1.3, disjointness.** For any two ranges and any [list of aliases](#address-decoding), the test says yes exactly if no address of the one reaches the same physical byte as an address of the other.
4. **Layouts that `Fits`.** On a board where no second address below 2^56 reaches the RAM below the device tree, the parts of every such layout are pairwise disjoint by the test, and each is disjoint from all that the profile reserves.

All three checks accept everything that they should, so a check that always says no does not meet the claim.

## Files

`proof/k1` is the Rocq library `K1` of the whole stage. K0.11 and K0.12 have `k11` and `k12`, which are other things. Each file imports the [shared definitions](../proof/k11/Shared.v) and restates none.

| File | Step | Imports |
| --- | --- | --- |
| `Address.v` | K1.1 | The pinned model, `Shared.v` |
| `Region.v` | K1.2 | `Address.v`, `Shared.v` |
| `Disjoint.v` | K1.3 | `Region.v`, and the example layout from `Sample.v` |

**One shared definition changes.** `in_part` says which addresses belong to a part of a layout. The same is needed for a range that is no part, such as a reserved one. So `Shared.v` gets the general definition, and `in_part` becomes a case of it with the same meaning:

```coq
Definition in_extent (e : Extent) (a : N) : Prop := extent_start e <= a /\ a < extent_start e + extent_size e.
Definition in_part (L : Layout) (p : Part) (a : N) : Prop := in_extent (place_of L p) a.
```

## K1.1 · Addresses

```coq
Definition address_space : N := 2 ^ Z.to_N physaddr_bits.
Definition address_value (p : physaddr) : N := Z.to_N (uint (bits_of_physaddr p)).
Definition physical_address (a : N) : option physaddr :=
  if a <? address_space then Some (Physaddr (Z_to_bv 64 (Z.of_N a))) else None.
Definition address_plus (p : physaddr) (n : N) : option physaddr := physical_address (address_value p + n).
```

`physaddr` is the model's own type. `physaddr_bits` is the model's own constant, the one that `pmpWriteAddr` uses, so the width is not written down a second time. `address_width` says that it is 56.

| Theorem | Statement |
| --- | --- |
| `physical_exact` | `physical_address a = Some p <-> a < address_space /\ address_value p = a` |
| `physical_total` | `(exists p, physical_address a = Some p) <-> a < address_space` |
| `plus_exact` | `address_plus p n = Some q <-> address_value p + n < address_space /\ address_value q = address_value p + n` |

### What each conversion protects against

| From | To | What could go wrong | What protects |
| --- | --- | --- | --- |
| A number | `physaddr`, which has 64 bits | The number is 2^64 or more, and the model's type drops its high bits | `physical_address` refuses it |
| A number | An address for a PMP register | The number has a bit from 56 to 63. `pmpMatchAddr` compares all 64 bits, so to the model 2^56 + a is another address than a, and no alias. But a write to an unlocked register, `pmpWriteAddr`, keeps only bits 53 to 0 of its operand, which stand for address bits 55 to 2, and drops the others without a sign. A region at 2^56 + a would get the entry of a region at a | `physical_address` refuses it already, because its bound is 2^56 and not 2^64 |
| `physaddr` | A number | Nothing. `address_value` reads all 64 bits, as `pmpMatchAddr` does | |
| An address and an offset | `physaddr` | The sum wraps | It is a sum of numbers, checked like any other |

Two evaluations show the second row in the pinned model, for a = 0x80000000 and 4 KiB. The register value for this region is 0x200001ff. For 2^56 + a it would be 2^54 + 0x200001ff.

* `high_bit_compared`: an active NAPOT entry with 0x200001ff matches an access of one byte at a and gives `PMP_NoMatch` for one at 2^56 + a.
* `high_bit_dropped`: written to an unlocked register that holds 0, both values leave 0x200001ff.

They say nothing about an encoder. That no accepted address loses a bit in one is a claim of K1.6.

The profile also requires that the target has no high-bit aliases. That is a fact about a board. Nothing here proves it.

## K1.2 · Regions

```coq
Definition extent_end (e : Extent) : N := extent_start e + extent_size e.
Definition is_region (e : Extent) : bool := (0 <? extent_size e) && (extent_end e <=? address_space).
```

There is no new type. A region is an `Extent` that passes `is_region`. The end is a number without a width, so it cannot wrap.

| Theorem | Statement |
| --- | --- |
| `region_exact` | `is_region e = true <-> (exists a, in_extent e a) /\ forall a, in_extent e a -> a < address_space` |
| `region_bytes` | If `is_region e = true`, then `physical_address (extent_start e + j)` is an address for every `j < extent_size e`. And for every address `p` of the model, `in_extent e (address_value p)` holds exactly if `p` is one of these |
| `part_region` | If `Fits f L` and `0 < part_size L p`, then `is_region (place_of L p) = true` |

`part_region` needs its second premise. `Fits` allows `Text`, `FixedData` and `KernelState` to be empty if the footprint asks for no byte of them. All other parts are pages or windows and have at least 8 bytes. An empty part is no region, and the disjointness test treats it correctly as a range without bytes.

## K1.3 · Disjointness

### Address decoding

The pinned model decides from the whole address what answers a request, and a request to RAM carries the whole address. The answer comes from outside the model, and our proofs assume that RAM answers with the byte of exactly that address. So nothing there has two addresses. If the test only compared numbers, the row's words "after address decoding" would say nothing. A real board may answer several addresses with one byte. So decoding is an argument of the test: a list of mirrors, each of which sends the addresses of one range to those of another.

```coq
Record Mirror := mirror { mirror_at : Extent; mirror_of : N }.
Definition redirect (r : Mirror) (a : N) : N :=
  let s := extent_start (mirror_at r) in
  if (s <=? a) && (a <? extent_end (mirror_at r)) then mirror_of r + (a - s) else a.
Definition byte_reached (m : list Mirror) (a : N) : N := fold_left (fun b r => redirect r b) m a.
```

`byte_reached m a` is the number of the byte that address `a` reaches. The mirrors apply once each, in the order of the list, so a mirror that points into another one has to come before it. With the empty list every address reaches the byte of its own number. That is how our proofs read RAM, and the board that the profile requires.

**The list is a statement about a board, and it is trusted.** The theorem is about every list. Which list is right for a board can only be checked on that board, and that check stays open.

### The test

```coq
Definition from_to (s e : N) : Extent := extent s (e - s).
Definition split_at (r : Mirror) (x : Extent) : list Extent :=     (* the part of x below, in and above the mirror *)
  let s := extent_start (mirror_at r) in
  let e := extent_end (mirror_at r) in
  let first := N.max (extent_start x) s in
  [from_to (extent_start x) (N.min (extent_end x) s);
   extent (mirror_of r + (first - s)) (N.min (extent_end x) e - first);
   from_to (N.max (extent_start x) e) (extent_end x)].
Definition ranges_reached (m : list Mirror) (x : Extent) : list Extent :=
  fold_left (fun l r => flat_map (split_at r) l) m [x].
Definition share_byte (x y : Extent) : bool :=
  N.max (extent_start x) (extent_start y) <? N.min (extent_end x) (extent_end y).
Definition disjoint_regions (m : list Mirror) (x y : Extent) : bool :=
  forallb (fun u => forallb (fun v => negb (share_byte u v)) (ranges_reached m y)) (ranges_reached m x).
```

Subtraction of numbers stops at 0, so a piece that does not exist is an empty range. An empty range shares no byte with any other. Each mirror triples the number of pieces, so this is meant for a few mirrors. The profile has none.

| Theorem | Statement |
| --- | --- |
| `disjoint_exact` | `disjoint_regions m x y = true <-> forall a b, in_extent x a -> in_extent y b -> byte_reached m a <> byte_reached m b`, for every `m`, `x` and `y`. They need not be regions |
| `reserved_exact` | An address is in one of the `reserved_ranges` exactly if it is below 2^56 and outside `[0x80000000, 0x87e00000)`. `reserved_regions`: all three are regions, and they end at 0x80000000, 0x88000000 and 2^56. The numbers are written out, so a wrong constant in `Shared.v` fails here |
| `fits_disjoint` | If `Fits f L` and `Unaliased m`, then every two different parts of `L` are disjoint by the test, and so is each part from each reserved range |

```coq
Definition ram_end : N := 0x88000000.
Definition reserved_ranges : list Extent := [from_to 0 ram_base; from_to fdt ram_end; from_to ram_end address_space].
Definition Unaliased (m : list Mirror) : Prop :=
  forall a b, ram_base <= a < fdt -> b < address_space -> byte_reached m b = byte_reached m a -> b = a.
```

`reserved_ranges` are those of the profile's [physical map](k02-profile.md#physical-map): all devices and holes, the device tree and everything above RAM. `Unaliased` says that no second address below 2^56 reaches the RAM that a layout may use. It is a part of what the profile requires, which is no aliases at all. The rest stays a separate requirement, also for devices, for the reserved RAM and for addresses at 2^56 or above. **Both are external premises and claimed for no board.**

* It can hold. `unaliased_none`: without mirrors. `unaliased_device`: with a device whose registers appear twice.
* Without any such premise `fits_disjoint` would be false. `aliased_parts`: K0.11's example layout fits. On a board where the page of B's data shows that of A, `Unaliased` fails and the test says that the two parts are not disjoint. Without the mirror it says that they are.

**Padding** needs no rule of its own. A part covers all bytes of its extent, used or not, so a range in the unused end of a part is not disjoint from it. The gap between two parts belongs to neither. A later row that uses it has to declare a range for it.

## Controls

Each file has one table of cases with fixed answers, before its general theorems. A control changes one definition in a disposable copy. Rocq then has to reject the table, with exactly the answers below, and nothing before it. The remaining answers show that the changed check still works otherwise. Later K1 files import the rejected one and are left out.

**`address_answers`** reads back each number through `physical_address`.

| Number | 0 | `ram_base` | 2^56 − 1 | 2^56 | 2^56 + `ram_base` | 2^64 + `ram_base` |
| --- | --- | --- | --- | --- | --- | --- |
| Fixed | itself | itself | itself | none | none | none |
| `unchecked`: `if a <? address_space` becomes `if true` | same | same | same | itself | itself | **`ram_base`** |

**`region_answers`** asks `is_region`.

| Start | `ram_base` | 2^56 − 4096 | 0 | `ram_base` | 2^56 − 4096 | `ram_base` |
| --- | --- | --- | --- | --- | --- | --- |
| Size | 1 | 4096 | 2^56 | 0 | 4097 | 2^64 − `ram_base` + 4096 |
| Fixed | yes | yes | yes | no | no | no |
| `empty`: without `(0 <? extent_size e) &&` | same | same | same | **yes** | same | same |
| `wrap`: `extent_end e mod 2 ^ 64 <=? address_space` | same | same | same | same | same | **yes** |

**`disjoint_answers`** asks `disjoint_regions`. Page n is the 4 KiB at `ram_base` + 4096 n. The device is 8 bytes at 0x10000000 and its double the next 8 bytes. "Double" as a mirror sends the second range to the first. "RAM twice" sends the 128 MiB at 0x100000000 to `ram_base`.

| | Mirrors | Ranges | Fixed | `touching` | `overlap` | `alias` |
| ---: | --- | --- | --- | --- | --- | --- |
| 1 | None | Page 0, page 2 | yes | same | same | same |
| 2 | None | Page 0, page 1 | yes | **no** | same | same |
| 3 | None | The last 4 KiB below `fdt`, all from `fdt` to `ram_end` | yes | **no** | same | same |
| 4 | None | The device, its double | yes | **no** | same | same |
| 5 | Double | Page 0, all below `ram_base` | yes | **no** | same | same |
| 6 | None | Page 0, 4 KiB from its last byte on | no | same | **yes** | same |
| 7 | None | Page 0, its last 8 bytes | no | same | same | same |
| 8 | Double | The device's double, the device | no | same | same | **yes** |
| 9 | RAM twice | Page 0, all from `ram_end` to 2^56 | no | same | same | **yes** |

* `touching`: in `share_byte`, `<?` becomes `<=?`. This test is too strict.
* `overlap`: in `share_byte`, the left side gets `+ 1`. This test misses one byte.
* `alias`: the body of `ranges_reached` becomes `[x]`, for both ranges. This test ignores decoding. Case 8 has its alias in the first range and case 9 in the second, so a test that decodes only one of them fails too.

The message is `Unable to unify "[fixed answers]" with "[changed answers]"` at the `reflexivity` of the table. The tool compares it in full, with the line.

## Checks

`tools/proofs.py` compiles the new files with the others and keeps its audit: no theorem here may use an axiom or a function that the model leaves undefined. The controls are options of the same command. One command, `tools/k1_verify.py`, runs all trials of the checkpoint and compares them. Later checkpoints of the stage extend it.

The recheck of all machine proofs in one file is due at the end of K1. These theorems take none of the functions that it makes variables. Their names are compared with those of the other proofs and of the model now, because a clash would only show then.

## What stays trusted or open

* **The definitions.** A wrong one gives a correct theorem about the wrong thing.
* **The board.** That it has no aliases, and its physical map. The [target check](k02-profile.md#target-qualification-checklist) of the physical map names K1.1 to K1.3. They supply the checks and no observation, so it stays open.
* **How the checks are run on a host.** K2.3 decides that. An answer computed outside Rocq is trusted as such.
* **The access itself.** Which bytes an instruction reaches, and what PMP allows, are claims of K1.6 to K1.9.
