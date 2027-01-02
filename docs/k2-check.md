# K2.3 · The host check of a manifest

[Requirement](steps/02-boot.md) · [Manifest format](k2-manifest.md) · [Shared definitions](k11-rocq.md) · [Contract v0.5.1](contract.md)

The [parser of K2.2](k2-manifest.md#k22--the-parser) checks the constant words of a manifest and the code of the first slot, and returns the other numbers. K2.3 compares the revision, the slot lengths and the layout with the trusted profile, and the lengths and the entry address of each client with the layout. With the parser this decides `Checked` of K0.11 for every candidate, apart from the form of its grants, if the revision of the profile is below 2^64. **Everything here is a function or a theorem in Rocq. There is no kernel code, image file or machine step in it.**

`BudgetOK`, `Fits` and `Loadable` in `proof/k11/Shared.v` are the independent inequalities. The check is written separately, with comparisons of numbers, and proved equal to them. It does not use their decision instances.

## The check

One file, `proof/k2/HostCheck.v`. It imports the shared definitions, `representable_region` of K1.4 and the files of K2.1 and K2.2. The functions are fixed here, because the [controls](#controls) change their text.

```coq
Definition budget_checked (c : Costs) (b : Slots) : bool :=
  let d := demand c in
  let client := opening_demand d + admission_demand d + user_demand d * ordinary (hardware c) in
  (0 <? user_demand d) && (client <=? ticks_a b) && (client <=? ticks_b b) &&
  (service_demand d <=? ticks_serve_a b) && (service_demand d <=? ticks_serve_b b) &&
  forallb (fun n => (n + transition_demand d <=? guard_demand d) && (n + guard_demand d <? 2 ^ 64))
    [ticks_a b; ticks_serve_a b; ticks_b b; ticks_serve_b b].

Definition part_checked (f : KernelFootprint) (L : Layout) (p : Part) : bool :=
  (needed_size f p <=? part_size L p) && (part_start L p mod part_alignment f =? 0) &&
  (ram_base <=? part_start L p) && (part_start L p + part_size L p <=? fdt) &&
  (negb (is_window p) || representable_region (place_of L p)).
Definition clear_of (f : KernelFootprint) (L : Layout) (p q : Part) : bool :=
  part_start L p + part_size L p + guard_gap f <=? part_start L q.
Definition layout_checked (f : KernelFootprint) (L : Layout) : bool :=
  (part_start L Boot =? ram_base) && forallb (part_checked f L) all_parts &&
  forallb (fun p => forallb (fun q => bool_decide (p = q) || clear_of f L p q || clear_of f L q p) all_parts)
    all_parts &&
  forallb (fun r => 4096 <=? part_size L (page_part r)) [BootPage; ScratchPage; StackPage; InputPage].

Definition client_checked (L : Layout) (x : Client) (a : ClientOutline) : bool :=
  let code := CodePart (role_of x) in
  (code_length a <=? part_size L code) && (data_length a <=? part_size L (DataPart (role_of x))) &&
  (entry_address a mod 4 =? 0) && (part_start L code <=? entry_address a) &&
  (entry_address a + 4 <=? part_start L code + code_length a).

Definition host_answers (T : Profile) (m : Outline) : list bool :=
  let L := outline_layout m in
  [outline_revision m =? profile_revision T; budget_checked (costs T) (outline_slots m);
   layout_checked (kernel_footprint T) L;
   client_checked L ClientA (outline_clients m ClientA) && client_checked L ClientB (outline_clients m ClientB)].
Definition host_check (T : Profile) (l : ByteString) : option Outline :=
  match parse_manifest l with Some m => if forallb id (host_answers T m) then Some m else None | None => None end.
```

* **The costs, the needed sizes and the required revision come from the profile `T` only.** A manifest has no field for a cost or a needed size. So "an understated footprint" can only mean a part that is smaller than the profile asks, and the check refuses it.
* **The four answers say which comparison failed:** revision, budget, layout, clients. There are no error codes. K2.4 owns the named mismatches.
* **The budget and the layout each have their own function and theorem,** for every cost vector c and every footprint f. The cost vector is the "explicit parameter for the admissible budget envelope" of the requirement: `BudgetOK` already takes it, and its demands are where K4.6 puts what it derives. Another form of `BudgetOK` would be a change of the shared definition.
* **`representable_region` is the clause of `Fits` on windows** for a part inside the RAM: at least 8 bytes, a power of two, and a start at a multiple of the size. The disjointness check of K1.3 is not used in place of the guard distance. It accepts two parts without a gap, which `Fits` refuses if the guard distance is positive. It also accepts an empty part strictly inside another one, which `Fits` always refuses.

## Theorems

| Theorem | Statement |
| --- | --- |
| `budget_exact` | For every c and b, `budget_checked c b = true <-> BudgetOK c b` |
| `layout_exact` | For every f and L, `layout_checked f L = true <-> Fits f L` |
| `clients_exact` | For every candidate C, `client_checked` says yes for both clients of `outline_of C`, with the layout of C, exactly if `Loadable (candidate_layout C) (client_programs C)` |
| `host_exact` | For every T, l and m, `host_check T l = Some m` exactly if `Fitting m`, `l = outline_bytes m` and all four answers for m are yes |
| `host_candidate` | The main result. If `profile_revision T < 2^64`, then for **every** candidate C and outline m: `host_check T (write_manifest C) = Some m` and `GrantsFormed (candidate_grants C)` hold together exactly if `Checked T C` and `m = outline_of C` |
| `accepted_candidate` | If `host_check T l = Some m`, there is a candidate C with `Checked T C`, `write_manifest C = l` and `outline_of C = m`. So nothing is accepted that belongs to no checked candidate. The proof takes a candidate without grants and with zeros as client code and data |
| `supported_admitted` | If `profile_revision T < 2^64` and `Supported T d`, then `host_check` accepts `write_manifest (manifest_for T d)` and returns the outline of `manifest_for T d` |
| `boot_pointers` | If `host_check T l = Some m`, the addresses [below](#the-boot-pointers) lie where they should |

No theorem here may use an axiom or a function that the model leaves undefined.

**Witness.** Case 1 of the table has four times yes. The examples of K2.1 are `Supported` by the sample profile of K0.11, so `supported_admitted` is not empty. The file ends with one accepted string: the manifest of the larger example, with the profile of case 1.

### What follows from acceptance

`accepted_candidate` gives `Checked T C` for a candidate with the layout, slots and revision of the outline. So everything that is proved from `Fits`, `BudgetOK` and `Loadable` holds for an accepted manifest. Apart from the boot pointers below, none of it is stated again here.

| Consequence | From |
| --- | --- |
| Every part lies in the RAM below the device tree and is as large as f asks. Any two are at least the guard distance apart | `Fits` |
| No two parts share a byte | `parts_apart`, and `fits_disjoint` for a board with `Unaliased` mirrors |
| Every part that some role may use has a PMP register value | `window_representable`, `needed_encoded` |
| The PMP entries suffice | `fixed_slots` of K1.9: for every layout that fits, eight of the 16 entries hold the window of each role, one entry for each such part. So the check asks nothing about their number. This is about the placement that K1.9 to K1.12 use. That the machine has 16 entries is a promise of the profile, which K2.6 checks as far as it can be observed |
| Each client slot has room for its positive number of user instructions, and a deadline set outside the guard cannot wrap | `user_work`, `deadline_fits` |

### The boot pointers

`boot_pointers` says, for the layout L of the outline m:

| Pointer | Statement |
| --- | --- |
| The first instruction of the boot code | `part_start L Boot = ram_base`, and the four bytes from `ram_base` lie in `Boot` |
| The four pages that an image names: `Boot`, `Scratch`, `Stack` and `Input` | The part begins at `ram_base` or above, ends at `fdt` or below and has at least 4096 bytes. For `Stack` this is the range of the kernel stack |
| The entry of A and of B | It is a multiple of 4. Its four bytes lie inside the stated length of the client's code, and inside the part |

* **The entry of S is not among them.** Neither the manifest nor the profile names it. K2.7 builds the saved context of S, so it has to say where S starts, and show that the address lies in the code of S. The start of `CodePart RoleS` would need no new field.
* **The end of the kernel stack need not be a multiple of 16.** `Fits` allows other sizes, so the check accepts them (case 2). If the code of K2.6 or K2.7 needs an aligned stack pointer, it has to round it down and show that what is left is enough. The loss then belongs in the needed size of `Stack`.

## What an accepted manifest does not mean

* **The grants, the store, the client bytes and the policy are not looked at.** The manifest does not contain them. The lengths of client code and data are claims until K2.5 binds them to the image.
* **No budget is shown to be enough for real code, and no size to be enough for a real kernel.** The profile is a symbol or a sample here. The first real numbers come with K4 to K6.
* **How the host runs the check is for K2.5.** An answer computed outside Rocq is trusted as such.
* **Nothing is said about an image file, a loader, boot or a board.**

## Controls

`host_case_answers` is one table of 26 cases with four fixed answers each, in the order of `host_answers`. It asks about outlines, and not about strings. Two comparisons of `budget_checked` can only fail alone with another cost vector: a user demand of 0, and the bound 2^64. They have no case. `budget_exact` covers them.

Every case starts from the larger example of K2.1: its layout, the slots 64, 64, 64 and 25, for A 20 bytes of code, 5 of data and the entry 0x80100008, for B 12, 3 and 0x87d00004. The profile has the revision 7 and the costs of K0.11's sample. Its footprint asks for exactly the sizes of that layout, with an alignment of 16 and a guard distance of 4096. With these costs 64 is both the least and the greatest length of `SlotA` and `SlotB`. `ServeA` has the greatest length and `ServeB` the least, 25. Case 2 breaks no condition, and each case from 3 on breaks exactly one. In the cases 11 and 17 the footprint is the one of K0.11's sample, which asks for nothing in `Stack` and `KernelState`.

| | Change | Answer no | Also accepted by |
| ---: | --- | --- | --- |
| 1 | None | | |
| 2 | `Stack` has 0x4011 bytes, so its end is no multiple of 16 | | |
| 3 | The revision is 8 | revision | `unpinned` |
| 4 | `SlotA` is 63, one tick short | budget | `shortslot` |
| 5 | `ServeB` is 24, one tick short | budget | |
| 6 | `ServeA` is 65, one tick too long for the guard | budget | |
| 7 | `Boot` starts at 0x80001000 | layout | |
| 8 | The profile asks for one byte more in `CodePart RoleS` | layout | `understated` |
| 9 | The profile asks for one byte more in `DataPart RoleS` | layout | `understated` |
| 10 | `Stack` has 0x400f bytes, one less than the profile asks | layout | `understated` |
| 11 | `Stack` has 4095 bytes | layout | |
| 12 | `Text` starts at 0x80010008, no multiple of 16 | layout | |
| 13 | `Text` starts at 0x7fff0000, below the RAM | layout | |
| 14 | `Stack` starts at 0x87dfbff0 with 0x4011 bytes, and ends one byte beyond `fdt`, where the device tree begins | layout | `overrun` |
| 15 | `Scratch` starts at 0x80044000, in the last 16 bytes of `Stack` | layout | |
| 16 | `Scratch` starts at 0x80045000, 4080 bytes behind `Stack` | layout | `gapless` |
| 17 | `KernelState` is empty and starts at 0x80010010, inside `Text` | layout | |
| 18 | `DataPart RoleS` has 0x3000 bytes at 0x80400000, a multiple of this size | layout | |
| 19 | `DataPart RoleS` starts at 0x80301000, half its size off | layout | |
| 20 | B's entry is 0x87d0000c, the first byte of the padding | clients | `padding` |
| 21 | The same entry, and B has 14 bytes of code. The last two bytes of the instruction are padding | clients | `padding` |
| 22 | A's entry is 0x80100006, no multiple of 4 | clients | |
| 23 | A's entry is 0x800ffffc, four bytes before its code | clients | |
| 24 | B has no code, and its entry is the start of its part | clients | `padding` |
| 25 | B's code is one byte longer than its part | clients | |
| 26 | B's data is one byte longer than its part | clients | |

A control changes one place of `HostCheck.v` in a disposable copy. Rocq then has to reject the table, and nothing before it. The cases in the last column get four times yes. All other answers stay.

| Control | The changed check | Text | Replaced by |
| --- | --- | --- | --- |
| `padding` | The four bytes of an entry may lie in the padding of the part | `part_start L code + code_length a` | `part_start L code + part_size L code` |
| `understated` | The needed sizes are not compared | `(needed_size f p <=? part_size L p) && ` | nothing |
| `gapless` | The guard distance is not counted | ` + guard_gap f` | nothing |
| `overrun` | The end of a part is not compared with `fdt` | ` && (part_start L p + part_size L p <=? fdt)` | nothing |
| `unpinned` | The revision is not compared | `outline_revision m =? profile_revision T` | `true` |
| `shortslot` | The length of `SlotA` is not compared with its demand | `(client <=? ticks_a b) && ` | nothing |

**The control of the row.** An entry in padding is `padding`. "A stack one byte beyond a window" can mean three things, and all are in the table. The kernel stack ends one byte beyond the RAM that a layout may use (case 14, `overrun`). It has one byte less than it needs (case 10, `understated`). The data of S, where its own stack will lie, needs one byte more than that window has (case 9, `understated`). Nothing here tells that stack from the other data of S.

**The tight region of S.** The code and the data of S are PMP windows, so one byte less is refused because it is no power of two, and shows nothing about f. Cases 8 and 9 therefore raise the need and leave the part.

## For later rows

| Row | What it gets, and what it has to do |
| --- | --- |
| K2.4 | For a revision below 2^64, `host_candidate` leaves only the form of the grants open for `Checked`, and a table that equals the one of the policy has it (`table_formed`). So if `write_manifest C` is accepted and `Agrees P C` holds, `Valid T P C` follows. An accepted string with the outline of C is not enough, because C can still ask for other access. The four answers are a start for the named mismatches |
| K2.5 | It decides how the host runs the check, and binds the stated lengths and the entry addresses to the bytes of the image |
| K2.6, K2.7 | The first stack pointer and the entry of S, as [above](#the-boot-pointers) |
| K2.7 | The same inequalities in machine code. Here the numbers have no upper bound. In words of 64 bits a sum such as start + size + guard distance can wrap, so it needs another order of the comparisons, or bounds first |
| K4.6, K4.11 | `budget_exact` holds for every c, and `host_exact` adds the comparison of the revision. That the slots are long enough for every phase, and that an admissible budget exists, stays with K4 |
| K6.9 | `budget_exact` and `layout_exact` with the final c and f. It freezes the revision below 2^64 |

## Checks

`tools/proofs.py` compiles the file with the others, and `tools/k2_verify.py` runs all trials of this stage. The new file imports K1, so the files of `proof/k2` get K1's folder as an option. This also changes the command for the files of K2.1 and K2.2. So the full run of this checkpoint keeps the compile of all proofs with `--fresh` and the recheck in one file, which still ends at K1.12. The files of K2 join it at the end of the stage.

## What stays trusted or open

* **The definitions.** A wrong clause of `Fits`, `BudgetOK` or `Loadable` gives a correct theorem about the wrong thing.
* **The profile.** Its costs, its needed sizes and its revision are taken as given.
