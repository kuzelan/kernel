# K1.9 · What a whole PMP window allows

[Requirement](steps/01-memory.md) · [Rights](k1-entries.md) · [One slot](k1-slot.md) · [Contract v0.5.1](contract.md)

## Claim and files

K1.9 has no kernel code. The three files in `proof/k1` follow `Readback.v` and precede the machine proofs
of K0.5–K0.12. Compile the model's existing `Config.v` before these files. `Stores.v` imports it for `k03_regions`.

* **`Priority.v`.** For any list that passes K1.7, the first entry sharing a byte decides each PMP check.
* **`Windows.v`.** With the window of A, B or S in a layout that fits, one PMP check in User passes exactly if one
  part covers its whole range and the role has that right. One vector of address values serves all three roles.
* **`Stores.v`.** Under the premises below, `checked_mem_write` issues only authorised writes, even before a fault.

## The first entry

```coq
Definition covers_access (e : Extent) (a n : N) : bool :=
  (extent_start e <=? a) && (a + n <=? extent_end e).
Fixpoint list_allows (asked : list Setting) (machine : bool) (op : AccessKind) (a n : N) : bool :=
  match asked with
  | [] => machine
  | Inactive :: rest => list_allows rest machine op a n
  | Opens e rd wr ex :: rest =>
      if share_byte e (extent a n) then
        covers_access e a n && (machine || match op with ReadOp => rd | WriteOp => wr | ExecuteOp => ex end)
      else list_allows rest machine op a n
  end.
Definition fault_for (op : AccessKind) : ExceptionType :=
  match op with
  | ReadOp => E_Load_Access_Fault tt
  | WriteOp => E_SAMO_Access_Fault tt
  | ExecuteOp => E_Fetch_Access_Fault tt
  end.
Definition reads_as (s : regstate) (asked : list Setting) : Prop :=
  readback_matches asked (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s) = true.
```

[K1.7](k1-encoding.md#all-16-entries) accepts up to 16 settings. Unused slots through slot 15 must be off.
It rejects locks, TOR and NA4. Even so, the list can be wrong for every role. [K1.3](k1-regions.md) supplies
`share_byte`. The model's `pmpRangeMatch` adds the unsigned address and width in `Z` without wrapping at 2^64.

If the first entry sharing a byte covers only part of this PMP check, the check faults at every privilege.
If it covers the whole access, every privilege except Machine needs the right. If no entry shares a byte,
only Machine passes. A load or store also checks memory attributes and may make several PMP checks.

**For K1.10 and K3.** Accepted NAPOT blocks are unlocked with both ends multiples of eight. An aligned Machine
access of 1, 2, 4 or 8 bytes therefore passes PMP. Even in Machine mode a single PMP check faults if the first
entry sharing a byte covers only part of the checked range. Use the effective privilege. On the
[profile](k02-profile.md), a kernel load or store with MPRV set and MPP = User counts as User.

## The window of a role

```coq
Definition window_of (r : Role) (L : Layout) (asked : list Setting) : Prop :=
  (forall x, In x asked -> x = Inactive \/ exists p, x = setting_for r p (place_of L p)) /\
  forall p op, authorised r op (object_of p) = true -> In (setting_for r p (place_of L p)) asked.
Definition within_part (L : Layout) (r : Role) (op : AccessKind) (a n : N) : bool :=
  existsb (fun p => authorised r op (object_of p) && covers_access (place_of L p) a n) all_parts.
Definition may_use (L : Layout) (r : Role) (op : AccessKind) (b : N) : Prop :=
  exists p, authorised r op (object_of p) = true /\ in_part L p b.
```

`window_of` requires each active setting to match one part's extent and the role's exact rights there. Every
part the role may use must occur. Since `Fits` keeps parts apart, any order, gaps and repeated settings are allowed.

Assume `reads_as s asked`. Take any 64-bit address `p` (even above 2^56), any `width` from 1 to 4096 and any
data load, data store or fetch `op`. Let `a = address_value p` and `n = Z.to_N width`. For any privilege `priv`,
`P priv` means `result_in s (pmpCheck p width (access_of op) priv)`. An outer `None` means the runner cannot
handle an effect. In `Some (inl None)` PMP allows the access. Write `answer b` for
`Some (inl (if b then None else Some (fault_for op)))`. The last three rows also assume `Fits f L` and
`window_of r L asked` for any `f L r`. There `bytes` means `forall j, j < n -> may_use L r op (a + j)`.

| Theorem | Statement |
| --- | --- |
| `priority_exact` | `P priv = answer (list_allows asked (generic_eq priv Machine) op a n)` |
| `window_exact` | `P User = answer (within_part L r op a n)` |
| `window_bytes` | `P User = Some (inl None) -> bytes` |
| `aligned_bytes` | For `width` in [1, 2, 4, 8] and `a mod n = 0`, `bytes -> P User = Some (inl None)` |

The converse fails without alignment. In the example A may read all eight bytes from 0x80010ffc, four in
its code and four in its data. One PMP check refuses the eight together. The load below reads them in two pieces.

## A placement for K1.10

```coq
Definition slot_vectors (l : list (Z * Z)) :=
  holding (map (fun '(i, (c, v)) => (Z.of_nat i, c, v)) (List.combine (seq 0 (length l)) l)).
Definition window_parts : list Part :=
  [CodePart RoleA; DataPart RoleA; CodePart RoleB; DataPart RoleB;
   CodePart RoleS; DataPart RoleS; StorePart; GrantsPart].
Definition window_settings (L : Layout) (r : Role) :=
  map (fun p => setting_for r p (place_of L p)) window_parts.
Definition role_entries (L : Layout) (r : Role) : list (Z * Z) :=
  map (fun p => let c := config_for r p in
    (bv_unsigned c, match encode_region (place_of L p) with Some v => bv_unsigned v | None => 0%Z end))
    window_parts.
Theorem fixed_slots :
  forall f L, Fits f L -> exists v : vec (mword 64) 64, forall r, exists c : vec (mword 8) 64,
    slot_vectors (role_entries L r) = (c, v) /\
    (forall i p, nth_error window_parts i = Some p ->
      vec_access_dec c (Z.of_nat i) = config_for r p /\
      encode_region (place_of L p) = Some (vec_access_dec v (Z.of_nat i))) /\
    (forall i, 8 <= i < 64 -> vec_access_dec c i = Z_to_bv 8 0) /\
    readback_matches (window_settings L r) c v = true /\ window_of r L (window_settings L r).
```

**Recommended placement.** Give each part a fixed slot, using eight of 16 slots. `holding` zeros the rest.
The table gives the configuration bytes in slot order and the example's start addresses, all in hexadecimal.

| Role | A code | A data | B code | B data | S code | S data | Store | Grants |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | 1d | 1b | 00 | 00 | 00 | 00 | 00 | 00 |
| B | 00 | 00 | 1d | 1b | 00 | 00 | 00 | 00 |
| S | 00 | 00 | 00 | 00 | 1d | 1b | 19 | 19 |
| Start | 80010000 | 80011000 | 80012000 | 80013000 | 80014000 | 80015000 | 80016000 | 80016020 |

One write of `pmpcfg0` updates the slots [byte by byte](k1-slot.md#order-and-synchronisation). To switch this
way, setup must write and separately compare all eight encoded addresses, also those of slots that are off.
No switch may change them. Slots 8 to 15 must stay off, because this write does not reach them. A following TOR
entry could use an inactive slot's address, but K1.7 refuses TOR.
`readback_matches` ignores that address in the outgoing window. For example, A's comparison passes with the value
of A's data, 0x200045ff, in inactive slot 3. With B's bytes, B's comparison fails and User PMP allows an eight-byte
write at 0x80011000 (A) and refuses it at 0x80013000 (B). K1.10 must check the target window before committing
the switch.

Packing one entry for each part that the role may use takes at most four slots and requires changing addresses
while slots are off. `window_exact` covers either placement.
[`profile_shape`](../proof/k02/Profile.lean) fixes 16 slots and a four-byte grain and also proves `4 ≤ slots`.
K2.3 must check the chosen placement's demand. K2.6 checks the observable initial machine state against the
[profile](k02-profile.md). Undetectable deviations remain for target qualification.

## Split accesses

`check_pma_with_pmp_priority` checks the memory attributes of the whole range first. On failure it asks PMP
about that range to give a PMP fault priority. On success the model uses `split_misaligned` to choose the pieces.

```coq
Definition write_replies := (nat -> option bool + Arch.abort)%type.
Definition bus_piece := (AccessKind * N * N)%type.
Fixpoint bus_run {E A} (s : regstate) (replies : write_replies) (m : Defs.monad E A) {struct m}
    : option (list bus_piece * (A + E)) :=
  let record op q := @option_map (list bus_piece * (A + E)) (list bus_piece * (A + E))
    (fun '(es, x) => ((op, Z.to_N (bv_unsigned (Interface.MemReq.address q)), Interface.MemReq.size q) :: es, x)) in
  match m with
  | Interface.Ret x => Some ([], inl x)
  | Interface.Next o k =>
      match o in Interface.outcome _ T return
        (T -> write_replies -> option (list bus_piece * (A + E))) -> option (list bus_piece * (A + E)) with
      | Interface.RegRead r _ => fun go => go (register_lookup r s) replies
      | Interface.MemWrite q _ _ => fun go => record WriteOp q (go (replies O) (fun i => replies (S i)))
      | Interface.MemRead q => fun go => record ReadOp q (go (inl (Z_to_bv _ 0, Z_to_bv _ 0)) replies)
      | Interface.MemAddressAnnounce _ => fun go => go tt replies
      | Interface.ExtraOutcome e => fun _ => Some ([], inr e)
      | _ => fun _ => None
      end (fun x rs => bus_run s rs (k x))
  end.
Definition piece_allowed L r '((op, a, n) : bus_piece) :=
  match op with WriteOp => within_part L r WriteOp a n | _ => false end.
Theorem store_pieces :
  forall f L r asked s a width data replies, Fits f L -> window_of r L asked -> reads_as s asked ->
    register_lookup htif_tohost_base s = None -> In width [1; 2; 4; 8] ->
    exists es answer,
      bus_run s replies (checked_mem_write (Physaddr a) width data (Store Data) PBMT_PMA User tt false false false)
        = Some (es, answer) /\ Forall (fun e => piece_allowed L r e = true) es.
```

`bus_run` keeps requests in order, including those before an exception. Writes take successive replies starting
at index zero. Memory reads get zeros and register reads use `s`. An address announcement adds no request.
A register write, barrier or choice gives `None`. For every address, data word and reply stream, even with
aborts, `store_pieces` rules out those effects, including device register writes, and excludes memory reads.
It leaves the answer free and says nothing about which writes commit. Only the examples fix particular results.

| Premise | Who supplies it |
| --- | --- |
| `Fits f L` | K2.3 on the host and K2.7 at boot |
| `window_of r L asked` and `reads_as s asked` | K1.10–K1.12 at commit, K2.9 at handoff to an active role, K3.5 at entry |
| `register_lookup htif_tohost_base s = None` | The platform, as in [K1.8](k1-slot.md#entry-conditions) |
| Plain User store, flags clear, width 1, 2, 4 or 8 | K3.6, for the instructions to which this applies |

K2.6 assumes no `tohost` device and K2.9 includes this in its `target`. Otherwise it could overlap writable RAM.
The timer lies below RAM and the signature device is off. No premise fixes `pma_regions`.

**No rollback assumption.** `checked_mem_write` checks each piece with PMP at its own address and width and,
on success, issues the write before checking the next piece. For this plain store `translate_and_write_value`
calls `mem_write_ea` after the translation and before the write. That function checks the pieces in order, stops at
the first fault and may announce addresses without writing memory. In A's eight-byte example at 0x80011ffc with
`k03_regions`, `checked_mem_write` issues a four-byte write before the fault at 0x80012000.
`vmem_write_addr` faults there without issuing a write. K3.6 must allow for partial effects under ISA 1.12 §3.7.1.

[K0.12](k12-spec.md#outcome-of-a-load) proves a whole User load in one 4 KiB window. There a late fault keeps
earlier reads and leaves the destination unchanged. For the windows of A, B and S, `window_exact` gives the PMP
decision in User for each piece that is checked.

## Tables and controls

Make one change in a copy. Require exit 1 and only `Unable to unify "<fixed>" with "<changed>".` at
`reflexivity` on `Proof. vm_compute. reflexivity. Qed.` before the general proofs. Compare both answers and
the line in full as in `tools/k1_rocq.py`. All unmentioned answers stay fixed. Restore and replay.

Start with `init_regstate` and set `pmpcfg_n` and `pmpaddr_n` with `register_set` and `slot_vectors`.
For `pmpCheck`, + means `Some true` (allowed), − means `Some false` (the access fault of that kind).
Every other result would give `None`. R, W and X stand for read, write and fetch. Sizes are in bytes.

**`priority_answers`.** The model gives the first list and `list_allows` after readback gives the second.
Both must match the fixed answers. C and D are A's code (RX) and data (RW). Entry W opens both as one RW block.
T opens eight bytes at 0x80011008 for RW. Z opens eight at zero for R. O is off with byte 3 and address value 1.

| Cases | Entries | Privilege | Start | Accesses in order | Fixed |
| --- | --- | --- | --- | --- | --- |
| 1, 2 | C D | User | 0x80010000 | X4 W8 | + − |
| 3, 4 | W C D | User | 0x80010000 | X4 W8 | − + |
| 5, 6 | C D W | User | 0x80010000 | X4 W8 | + − |
| 7, 8 | T D | User, Machine | 0x80011004 | W8 each | − − |
| 9 | C D | Machine | 0x80010000 | W8 | + |
| 10 | O D | User | 0x80011000 | W4096 | + |
| 11 | D | User | 0x80010000 | R1 | − |
| 12, 13 | Empty | User, Machine | 0x80010000 | X4 each | − + |
| 14 | Z | Machine | 2^64 − 4 | R8 | + |

**`default`** changes `[] => machine` to `[] => true`. Only the second list changes, to + in 11 and 12.

**`window_answers`.** `adjacent_fit` proves `Fits adjacent_footprint adjacent_layout`. Required size and alignment
are 32 bytes and `guard_gap` is zero. Boot through Input take the first seven 4 KiB pages in `all_parts` order
from `ram_base`. In the placement table each part takes 4 KiB except the store and grants, each 32 bytes.
Comparing `role_entries` with `window_settings` for A, B and S gives `[true; true; true]`. The second list
uses `pmpCheck` in User even if the comparison fails. Starts are hexadecimal.

| Cases | Role | Start and access in order | Fixed |
| --- | --- | --- | --- |
| 1–2 | A | 80010000 X4, 80010000 W1 | + − |
| 3–5 | A | 80010ffc R8, 80010ffc R4, 80011000 R4 | − + + |
| 6–8 | A | 80011ff8 W8, 80011000 X4, 80011ffc W8 | + − − |
| 9–11 | A | 80012000 R8, 80016000 R8, 80016020 R8 | − − − |
| 12–14 | B | 80012000 X4, 80013000 W8, 80011000 R8 | + + − |
| 15–17 | S | 80014000 X4, 80015000 W8, 80016000 R8 | + + + |
| 18–20 | S | 80016000 W8, 80016020 R8, 8001601c R8 | − + − |
| 21–22 | S | 80016020 W8, 80000000 R8 | − − |

* **`shadow`** prefixes `role_entries` with `(match r with RoleA => [(0x1b, 0x200043ff)%Z] | _ => [] end) ++`.
  This puts W first for A. A's comparison gives false. Cases 1–3 become **− + +**.
* **`kept`** replaces `config_for r p` in `role_entries` with
  `config_for (match p with StorePart => if same_role r RoleA then RoleS else r | _ => r end) p`.
  A's comparison gives false. Case 10 becomes **+**. A can read the store.
* **`missing`** replaces `config_for r p` there with `match p with GrantsPart => Z_to_bv 8 0 | _ => config_for r p end`.
  S's comparison gives false. Case 19 becomes **−**. This breaks the readback required by `fixed_slots` and
  denies S a required read.

**`store_answers`.** Use A's window with `cur_privilege` set to User and `pma_regions` to `k03_regions`.
Each call takes eight bytes. Stores use 0x1122334455667788 and replies `inl (Some true)`. Clear all flags.
Use `PBMT_PMA` and User for checked calls. For `vmem_write_addr` use User, mask length zero and no guest. Require
access faults of the right kind. The last column is `forallb (piece_allowed adjacent_layout RoleA)` where shown.

| Call | Start | Requests in order | Result | All writes authorised |
| --- | --- | --- | --- | --- |
| `checked_mem_write` | 80011ff8 | W8 at 80011ff8 | `Ok true` | yes |
| | 80011ffc | W4 at 80011ffc | fault at 80012000 | yes |
| | 80011ff9 | W1 at each byte 80011ff9 to 80011fff | fault at 80012000 | yes |
| | 80010ffc | none | fault at 80010ffc | yes |
| `checked_mem_read` | 80010ffc | R4 at 80010ffc and 80011000 | `Ok` | |
| | 80011ffc | R4 at 80011ffc | fault at 80012000 | |
| `vmem_write_addr` | 80011ffc | none | User store access fault, `excinfo` 80012000 | |
| `write_ram Write_plain` | 80011ffc | W8 at 80011ffc | `true` | **no** |

**`straddle`** changes `within_part L r WriteOp a n` to `within_part L r WriteOp a 1` in `piece_allowed`.
Only the last **no** becomes **yes**. The raw write bypasses the checks and split. Its last four bytes are in B's code.

## Checks and limits

* In `tools/k1_rocq.py`, schedule the model's existing `Config.v` once before the K1 files so `Stores.v`
  can import `k03_regions`. Keep K1 ahead of the machine proofs of K0.5–K0.12.
* Extend `tools/k1_rocq.py` and `tools/k1_verify.py` for the files, names, five controls and restorations.
  `tools/proofs.py` must audit each theorem. Expect `plat_term_write` for `store_pieces` and both
  `plat_term_write` and `match_reservation` for `store_answers` because it includes `vmem_write_addr`.
  Require all other theorems here to be closed. The [recheck in one file](harness.md#checkpoints) is due at K1.12.
* Trust the definitions and pinned translation. The runs prove no general theorem. K1.10–K1.12 cover switching.
  K3.6 covers instructions. Hardware and all [target checks](k02-profile.md#target-qualification-checklist) stay open.
