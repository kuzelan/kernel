-- K0.2, one abstract handoff on the external profile in docs/k02-profile.md.
-- No transition, loader success, check result or approval is an input.
namespace K02

abbrev Word := UInt64
abbrev Offset := Fin 4096
abbrev Page := Offset → UInt8

inductive Region where
  | code | scratch | stack | input
  deriving DecidableEq

def harts := 1
def slots := 16
def grain := 4
def base := 0x80000000
def ramEnd := base + 128 * 1024 * 1024
def fdt := ramEnd - 2 * 1024 * 1024

def number : Region → Nat
  | .code => 0
  | .scratch => 1
  | .stack => 2
  | .input => 3

def start (p : Region) := base + 4096 * number p
def addr (p : Region) (j : Offset) := start p + j.val

-- Half-open intervals. Reserve the whole physical complement, including holes.
abbrev Apart (a b c d : Nat) := b ≤ c ∨ d ≤ a

theorem profile_shape :
    harts = 1 ∧ slots = 16 ∧ 4 ≤ slots ∧ grain = 4 ∧
    base = 0x80000000 ∧ ramEnd = 0x88000000 ∧ fdt = 0x87e00000 ∧
    Apart base ramEnd 0 0x80000000 ∧ Apart base ramEnd 0x88000000 (2^56) ∧
    start .code = base ∧ start .scratch = start .code + 4096 ∧
    start .stack = start .scratch + 4096 ∧ start .input = start .stack + 4096 ∧
    (∀ p, base ≤ start p ∧ start p + 4096 ≤ fdt) ∧
    (∀ p q, p ≠ q → Apart (start p) (start p + 4096) (start q) (start q + 4096)) ∧
    (∀ p j, start p ≤ addr p j ∧ addr p j < start p + 4096) := by
  refine ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, by decide, by decide,
          rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro p; cases p <;> decide
  · intro p q; cases p <;> cases q <;> decide
  · exact fun p j => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩

-- A key is one required observation. A missing selector readback differs
-- from an observation of absence. Indices 0..28 denote mhpmevent3..31.
inductive Key where
  | hartCount | mode | pc | isa | globalMask | fetch | scratchRead | scratchWrite
  | code (j : Offset)
  | stackWrite | status | misa | mie | mip | mtvec | mcounteren | menvcfg | mcountinhibit
  | mhartid | mvendorid | mimpid | mconfigptr | marchid
  | event (i : Fin 29)
  | count | granularity | cfg (i : Fin 16) | pmpaddr (i : Fin 16)
  | msip | mtimecmp | enable (i : Fin 3) | threshold
  | scratch (j : Offset) | stack (j : Offset) | input (j : Offset)
  | target | reset | addressMap | clock | interrupts | noDelegation | bare | pmuMask

inductive Duty where
  | minimum | entry | external
  deriving DecidableEq, Repr

abbrev Assignment := Key → Option Duty
abbrev Readback := Key → Bool

-- Independent transcription of the three rows of duties.
def required : Key → Duty
  | .hartCount | .mode | .pc | .isa | .globalMask | .fetch
  | .scratchRead | .scratchWrite | .code _ => .minimum
  | .stackWrite | .status | .misa | .mie | .mip | .mtvec
  | .mcounteren | .menvcfg | .mcountinhibit
  | .mhartid | .mvendorid | .mimpid | .mconfigptr | .marchid | .event _
  | .count | .granularity | .cfg _ | .pmpaddr _ | .msip | .mtimecmp
  | .enable _ | .threshold | .scratch _ | .stack _ | .input _ => .entry
  | .target | .reset | .addressMap | .clock | .interrupts
  | .noDelegation | .bare | .pmuMask => .external

-- Assign by subsystem. Leave a control at none if not classified.
def classify : Assignment
  | .target | .reset | .addressMap => some .external
  | .hartCount | .mode | .pc | .isa => some .minimum
  | .mhartid | .mconfigptr | .marchid | .mvendorid | .mimpid => some .entry
  | .bare | .noDelegation | .pmuMask => some .external
  | .misa | .status | .mcounteren | .event _ | .mcountinhibit | .menvcfg => some .entry
  | .clock | .interrupts => some .external
  | .globalMask => some .minimum
  | .mie => some .entry
  | .mip | .mtvec | .msip | .mtimecmp | .enable _ | .threshold => some .entry
  | .count | .granularity | .cfg _ | .pmpaddr _ => some .entry
  | .code _ | .fetch | .scratchRead | .scratchWrite => some .minimum
  | .scratch _ | .stack _ | .stackWrite | .input _ => some .entry

theorem controls_exact (k : Key) : classify k = some (required k) := by
  cases k <;> rfl

-- Check all offsets without rebuilding a nested predicate for each shorter
-- prefix of the page. The decision returns a proof or a refutation.
def checkBytes (p : Offset → Prop) [DecidablePred p] :
    (n : Nat) → n ≤ 4096 → Decidable (∀ j : Offset, j.val < n → p j)
  | 0, _ => isTrue fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | n+1, h =>
    match checkBytes p n (Nat.le_of_succ_le h) with
    | isFalse bad => isFalse fun all => bad fun j lt => all j (Nat.lt_succ_of_lt lt)
    | isTrue rest =>
      if last : p ⟨n, h⟩ then
        isTrue (by
          intro j lt
          cases Nat.lt_succ_iff_lt_or_eq.mp lt with
          | inl earlier => exact rest j earlier
          | inr eq => cases j; cases eq; exact last)
      else isFalse fun all => last (all ⟨n, h⟩ (Nat.lt_succ_self n))

local instance decidePage (p : Offset → Prop) [DecidablePred p] : Decidable (∀ j, p j) :=
  @decidable_of_iff _ (∀ j : Offset, j.val < 4096 → p j)
    ⟨fun all j => all j j.isLt, fun all j _ => all j⟩ (checkBytes p 4096 (Nat.le_refl _))

-- Executable enumeration, including every byte and indexed register.
abbrev Coverage (a : Assignment) (o : Readback) : Prop :=
  let ok := fun k => a k = some (required k) ∧ o k = true
  ok .hartCount ∧ ok .mode ∧ ok .pc ∧ ok .isa ∧ ok .globalMask ∧
  ok .fetch ∧ ok .scratchRead ∧ ok .scratchWrite ∧ (∀ j, ok (.code j)) ∧
  ok .stackWrite ∧ ok .status ∧ ok .misa ∧ ok .mie ∧ ok .mip ∧ ok .mtvec ∧
  ok .mcounteren ∧ ok .menvcfg ∧ ok .mcountinhibit ∧ ok .mhartid ∧
  ok .mvendorid ∧ ok .mimpid ∧ ok .mconfigptr ∧ ok .marchid ∧ (∀ i, ok (.event i)) ∧
  ok .count ∧ ok .granularity ∧ (∀ i, ok (.cfg i)) ∧ (∀ i, ok (.pmpaddr i)) ∧
  ok .msip ∧ ok .mtimecmp ∧ (∀ i, ok (.enable i)) ∧ ok .threshold ∧
  (∀ j, ok (.scratch j)) ∧ (∀ j, ok (.stack j)) ∧ (∀ j, ok (.input j)) ∧
  ok .target ∧ ok .reset ∧ ok .addressMap ∧ ok .clock ∧ ok .interrupts ∧
  ok .noDelegation ∧ ok .bare ∧ ok .pmuMask

-- The conjunction needs more than the default 128 nested instances.
set_option synthInstance.maxSize 512 in
local instance covered (a : Assignment) (o : Readback) : Decidable (Coverage a o) := by
  unfold Coverage
  infer_instance

def Evidence (a : Assignment) (o : Readback) :=
  ∀ k, a k = some (required k) ∧ o k = true

theorem coverage_exact (a : Assignment) (o : Readback) :
    Coverage a o ↔ Evidence a o := by
  constructor
  · rintro ⟨hc, m, pc, isa, mask, f, r, w, code, sw, status, misa, mie, mip, vec,
      counters, env, inhibit, hart, vendor, imp, ptr, arch, event, count, gran,
      cfg, addr, msip, cmp, enable, threshold, scratch, stack, input,
      target, reset, map, clock, interrupts, delegation, bare, pmu⟩ k
    cases k <;> first | assumption | apply code | apply event | apply cfg | apply addr
                       | apply enable | apply scratch | apply stack | apply input
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _, h _, fun _ => h _, h _, h _, h _, h _,
           h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, fun _ => h _, h _, h _,
           fun _ => h _, fun _ => h _, h _, h _, fun _ => h _, h _, fun _ => h _,
           fun _ => h _, fun _ => h _, h _, h _, h _, h _, h _, h _, h _, h _⟩

inductive Privilege where
  | machine | user
  deriving DecidableEq

-- The memory field is indexed by physical byte addr p j, using the disjoint
-- coordinates proved above. There is no comparison outside these four pages.
structure State where
  hartCount : Nat
  mode : Privilege
  pc : Word
  isa : Bool
  fetch : Bool
  scratchRead : Bool
  scratchWrite : Bool
  stackWrite : Bool
  memory : Region → Page
  status : Word
  misa : Word
  mie : Word
  mip : Word
  mtvec : Word
  mcounteren : Word
  menvcfg : Word
  mcountinhibit : Word
  mhartid : Word
  mvendorid : Word
  mimpid : Word
  mconfigptr : Word
  marchid : Word
  event : Fin 29 → Option Word
  count : Nat
  granularity : Nat
  cfg : Fin 16 → UInt8
  pmpaddr : Fin 16 → Word
  msip : UInt32
  mtimecmp : Word
  enable : Fin 3 → UInt32
  threshold : UInt32
  -- Free words. Represent even inactive trap saves as raw words.
  x : Fin 31 → Word
  mtime : Word
  counters : Fin 32 → Word
  mscratch : Word
  mepc : Word
  mcause : Word
  mtval : Word

-- x0 is fixed by construction, the stored words are x1 through x31.
def readX (s : State) : Fin 32 → Word
  | ⟨0, _⟩ => 0
  | ⟨n+1, h⟩ => s.x ⟨n, Nat.lt_of_succ_lt_succ h⟩

-- Raw reference, independent of the guards, classification and readbacks.
-- To test mask 0x8, divide by its weight and extract the low bit.
abbrev Minimum (T : Page) (s : State) :=
  s.hartCount = 1 ∧ s.mode = .machine ∧ s.pc = 0x80000000 ∧ s.isa = true ∧
  s.status.toNat / 0x8 % 2 = 0 ∧ s.fetch = true ∧ s.scratchRead = true ∧ s.scratchWrite = true ∧
  ∀ j, s.memory .code j = T j

abbrev RequiredEntry (T I : Page) (s : State) :=
  Minimum T s ∧ s.stackWrite = true ∧ s.status = 0x200000000 ∧
  s.misa = 0x8000000000100100 ∧ s.mie = 0 ∧ (s.mip = 0 ∨ s.mip = 0x80) ∧
  s.mtvec = 0 ∧ s.mcounteren = 0 ∧ s.menvcfg = 0 ∧ s.mcountinhibit = 0 ∧
  s.mhartid = 0 ∧ s.mvendorid = 0 ∧ s.mimpid = 0 ∧ s.mconfigptr = 0 ∧ s.marchid = 42 ∧
  (∀ i, s.event i = none ∨ s.event i = some 0) ∧
  s.count = 16 ∧ s.granularity = 4 ∧ (∀ i, s.cfg i = 0) ∧ (∀ i, s.pmpaddr i = 0) ∧
  s.msip = 0 ∧ s.mtimecmp = 0 ∧ (∀ i, s.enable i = 0) ∧ s.threshold = 0 ∧
  (∀ j, s.memory .scratch j = 0) ∧ (∀ j, s.memory .stack j = 0) ∧
  (∀ j, s.memory .input j = I j)

-- Effective access is primitive, independent of PMP modes and MPRV.
abbrev fetchable (_s : State) : Prop :=
  _s.fetch = true

abbrev clearConfig (s : State) (i : Fin 16) : Prop :=
  s.cfg i = 0

abbrev BootEnvelope (T : Page) (s : State) :=
  fetchable s ∧ s.scratchRead = true ∧ s.scratchWrite = true ∧
  s.hartCount = harts ∧ s.pc = UInt64.ofNat base ∧ s.mode = .machine ∧
  s.isa = true ∧ s.status.toNat / 8 % 2 = 0 ∧ ∀ j, s.memory .code j = T j

abbrev Controls (s : State) :=
  s.mie = 0 ∧ (s.mip = 0x80 ∨ s.mip = 0) ∧ s.mtvec = 0 ∧
  s.menvcfg = 0 ∧ s.mcounteren = 0 ∧ s.mcountinhibit = 0 ∧
  (∀ i, s.event i = some 0 ∨ s.event i = none)

abbrev Identity (s : State) :=
  s.marchid = 42 ∧ s.mhartid = 0 ∧ s.mvendorid = 0 ∧ s.mimpid = 0 ∧ s.mconfigptr = 0

abbrev Protection (s : State) :=
  (∀ i, clearConfig s i ∧ s.pmpaddr i = 0) ∧ s.count = slots ∧ s.granularity = grain

abbrev Devices (s : State) :=
  s.msip = 0 ∧ s.mtimecmp = 0 ∧ s.threshold = 0 ∧ ∀ i, s.enable i = 0

abbrev Entry (T I : Page) (s : State) :=
  BootEnvelope T s ∧ s.stackWrite = true ∧ s.status = 0x200000000 ∧
  s.misa = 0x8000000000100100 ∧ Controls s ∧ Identity s ∧ Protection s ∧ Devices s ∧
  ∀ j, s.memory .scratch j = 0 ∧ s.memory .stack j = 0 ∧ s.memory .input j = I j

theorem envelope_exact (T : Page) (s : State) : BootEnvelope T s ↔ Minimum T s := by
  constructor
  · rintro ⟨f, r, w, n, pc, m, isa, mask, code⟩
    exact ⟨n, m, pc, isa, mask, f, r, w, code⟩
  · rintro ⟨n, m, pc, isa, mask, f, r, w, code⟩
    exact ⟨f, r, w, n, pc, m, isa, mask, code⟩

theorem entry_exact (T I : Page) (s : State) : Entry T I s ↔ RequiredEntry T I s := by
  constructor
  · rintro ⟨boot, w, status, isa, ⟨mie, mip, vec, env, counter, inhibit, events⟩,
      ⟨arch, hart, vendor, imp, ptr⟩, ⟨pmp, n, g⟩, ⟨msip, cmp, threshold, enable⟩, mem⟩
    exact ⟨(envelope_exact T s).mp boot, w, status, isa, mie, mip.symm, vec, counter,
           env, inhibit, hart, vendor, imp, ptr, arch, fun i => (events i).symm,
           n, g, fun i => (pmp i).1, fun i => (pmp i).2, msip, cmp, enable, threshold,
           fun j => (mem j).1, fun j => (mem j).2.1, fun j => (mem j).2.2⟩
  · rintro ⟨boot, w, status, isa, mie, mip, vec, counter, env, inhibit, hart,
      vendor, imp, ptr, arch, events, n, g, cfg, address, msip, cmp, enable, threshold,
      scratch, stack, input⟩
    exact ⟨(envelope_exact T s).mpr boot, w, status, isa,
           ⟨mie, mip.symm, vec, env, counter, inhibit, fun i => (events i).symm⟩,
           ⟨arch, hart, vendor, imp, ptr⟩, ⟨fun i => ⟨cfg i, address i⟩, n, g⟩,
           ⟨msip, cmp, threshold, enable⟩, fun j => ⟨scratch j, stack j, input j⟩⟩

inductive Result where
  | insufficient | outside | mismatch | matched
  deriving DecidableEq, Repr

def diagnose (a : Assignment) (o : Readback) (T I : Page) (s : State) : Result :=
  if Coverage a o then
    if BootEnvelope T s then
      if Entry T I s then .matched else .mismatch
    else .outside
  else .insufficient

-- Reference the universal observation obligation, without the executable
-- enumeration. State every direction separately for any proposed answer.
theorem diagnostic_exact (a : Assignment) (o : Readback) (T I : Page) (s : State) (r : Result) :
    diagnose a o T I s = r ↔
      match r with
      | .insufficient => ¬ Evidence a o
      | .outside => Evidence a o ∧ ¬ Minimum T s
      | .mismatch => Evidence a o ∧ Minimum T s ∧ ¬ RequiredEntry T I s
      | .matched => Evidence a o ∧ RequiredEntry T I s := by
  have cov := coverage_exact a o
  have env := envelope_exact T s
  have entry := entry_exact T I s
  unfold diagnose
  split
  · rename_i c
    have ec := cov.mp c
    split
    · rename_i b
      have eb := env.mp b
      split
      · rename_i h
        have e := entry.mp h
        cases r
        · exact iff_of_false (by decide) (fun f => f ec)
        · exact iff_of_false (by decide) (fun f => f.2 eb)
        · exact iff_of_false (by decide) (fun f => f.2.2 e)
        · exact iff_of_true rfl ⟨ec, e⟩
      · rename_i h
        have ne := fun e => h (entry.mpr e)
        cases r
        · exact iff_of_false (by decide) (fun f => f ec)
        · exact iff_of_false (by decide) (fun f => f.2 eb)
        · exact iff_of_true rfl ⟨ec, eb, ne⟩
        · exact iff_of_false (by decide) (fun f => ne f.2)
    · rename_i b
      have nb := fun x => b (env.mpr x)
      cases r
      · exact iff_of_false (by decide) (fun f => f ec)
      · exact iff_of_true rfl ⟨ec, nb⟩
      · exact iff_of_false (by decide) (fun f => nb f.2.1)
      · exact iff_of_false (by decide) (fun f => nb f.2.1)
  · rename_i c
    have nc := fun x => c (cov.mpr x)
    cases r
    · exact iff_of_true rfl nc
    · exact iff_of_false (by decide) (fun f => nc f.1)
    · exact iff_of_false (by decide) (fun f => nc f.1)
    · exact iff_of_false (by decide) (fun f => nc f.1)

-- Supply the trusted reference T independently of the prescribed input I.
-- The family ranges over *every* pair, register file, time and pending bit.
structure Family where
  T : Page
  I : Page
  x : Fin 31 → Word
  mtime : Word
  mtip : Bool

def initial (w : Family) : State where
  hartCount := 1
  mode := .machine
  pc := 0x80000000
  isa := true
  fetch := true
  scratchRead := true
  scratchWrite := true
  stackWrite := true
  memory := fun
    | .code => w.T
    | .scratch | .stack => fun _ => 0
    | .input => w.I
  status := 0x200000000
  misa := 0x8000000000100100
  mie := 0
  mip := if w.mtip then 0x80 else 0
  mtvec := 0
  mcounteren := 0
  menvcfg := 0
  mcountinhibit := 0
  mhartid := 0
  mvendorid := 0
  mimpid := 0
  mconfigptr := 0
  marchid := 42
  event := fun _ => some 0
  count := 16
  granularity := 4
  cfg := fun _ => 0
  pmpaddr := fun _ => 0
  msip := 0
  mtimecmp := 0
  enable := fun _ => 0
  threshold := 0
  x := w.x
  mtime := w.mtime
  counters := fun _ => 0
  mscratch := 0
  mepc := 0
  mcause := 0
  mtval := 0

theorem admissible (w : Family) :
    BootEnvelope w.T (initial w) ∧ Entry w.T w.I (initial w) := by
  have minimum : Minimum w.T (initial w) :=
    ⟨rfl, rfl, rfl, rfl,
      (show (0x200000000 : Word).toNat / 8 % 2 = 0 by decide),
      rfl, rfl, rfl, fun _ => rfl⟩
  have timer : (initial w).mip = 0 ∨ (initial w).mip = 0x80 := by
    change (if w.mtip then (0x80 : Word) else 0) = 0 ∨
           (if w.mtip then (0x80 : Word) else 0) = 0x80
    cases w.mtip <;> decide
  exact ⟨(envelope_exact ..).mpr minimum, (entry_exact ..).mpr
    ⟨minimum, rfl, rfl, rfl, rfl, timer, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun _ => .inr rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
     fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

abbrev Mismatch (w : Family) (s : State) :=
  BootEnvelope w.T s ∧ ¬ Entry w.T w.I s

def locked (w : Family) : State :=
  { initial w with cfg := fun i => if i.val = 15 then 0x80 else 0 }

def inaccessible (w : Family) : State :=
  { initial w with fetch := false }

-- Inspect the actual slot and access guard directly in these two controls.
theorem locked_rejected (w : Family) : Mismatch w (locked w) := by
  refine ⟨(admissible w).1, ?_⟩
  rintro ⟨_, _, _, _, _, _, protection, _⟩
  exact (show (0x80 : UInt8) ≠ 0 by decide) (protection.1 ⟨15, by decide⟩).1

theorem inaccessible_excluded (w : Family) : ¬ BootEnvelope w.T (inaccessible w) :=
  fun h => Bool.false_ne_true h.1

theorem mie_rejected (w : Family) :
    Mismatch w { initial w with mie := 0x80 } := by
  refine ⟨(admissible w).1, ?_⟩
  rintro ⟨_, _, _, _, controls, _⟩
  exact (show (0x80 : Word) ≠ 0 by decide) controls.1

theorem mprv_rejected (w : Family) :
    Mismatch w { initial w with status := 0x200021800 } := by
  refine ⟨(envelope_exact ..).mpr ⟨rfl, rfl, rfl, rfl,
      (show (0x200021800 : Word).toNat / 8 % 2 = 0 by decide),
      rfl, rfl, rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨_, _, status, _⟩
  exact (show (0x200021800 : Word) ≠ 0x200000000 by decide) status

theorem monitor_status_rejected (w : Family) :
    Mismatch w { initial w with status := 0xa00000000 } := by
  refine ⟨(envelope_exact ..).mpr ⟨rfl, rfl, rfl, rfl,
      (show (0xa00000000 : Word).toNat / 8 % 2 = 0 by decide),
      rfl, rfl, rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨_, _, status, _⟩
  exact (show (0xa00000000 : Word) ≠ 0x200000000 by decide) status

theorem marchid_rejected (w : Family) :
    Mismatch w { initial w with marchid := 43 } := by
  refine ⟨(admissible w).1, ?_⟩
  rintro ⟨_, _, _, _, _, identity, _⟩
  exact (show (43 : Word) ≠ 42 by decide) identity.1

theorem stack_rejected (w : Family) :
    Mismatch w { initial w with stackWrite := false } :=
  ⟨(admissible w).1, fun h => Bool.false_ne_true h.2.1⟩

-- Change precisely one actual byte. Both references stay fixed.
def replaceByte (w : Family) (p : Region) (j : Offset) (b : UInt8) : State :=
  { initial w with memory := fun q k =>
      if q = p ∧ k = j then b else (initial w).memory q k }

theorem prefix_required (w : Family) (j : Offset) (b : UInt8) (diff : b ≠ w.T j) :
    ¬ BootEnvelope w.T (replaceByte w .code j b) := by
  have hit : (replaceByte w .code j b).memory .code j = b := if_pos ⟨rfl, rfl⟩
  rintro ⟨_, _, _, _, _, _, _, _, code⟩
  exact diff (hit.symm.trans (code j))

theorem image_required (w : Family) (j : Offset) (b : UInt8) :
    (b ≠ w.I j → Mismatch w (replaceByte w .input j b)) ∧
    (b ≠ 0 → Mismatch w (replaceByte w .scratch j b) ∧
             Mismatch w (replaceByte w .stack j b)) := by
  have hit (p : Region) : (replaceByte w p j b).memory p j = b := if_pos ⟨rfl, rfl⟩
  refine ⟨fun diff => ⟨(admissible w).1, ?_⟩,
          fun diff => ⟨⟨(admissible w).1, ?_⟩, ⟨(admissible w).1, ?_⟩⟩⟩
  · rintro ⟨_, _, _, _, _, _, _, _, mem⟩
    exact diff ((hit .input).symm.trans (mem j).2.2)
  · rintro ⟨_, _, _, _, _, _, _, _, mem⟩
    exact diff ((hit .scratch).symm.trans (mem j).1)
  · rintro ⟨_, _, _, _, _, _, _, _, mem⟩
    exact diff ((hit .stack).symm.trans (mem j).2.1)

-- Synthetic observations only. The full predicates and diagnostic run on
-- these same states, including the guard changed by each disposable control.
def sample : Family where
  T := fun j => if j.val = 0 then 0x13 else 0
  I := fun j => if j.val = 0 then 0x2a else if j.val = 4095 then 0x7e else 0
  x := fun _ => 0
  mtime := 0
  mtip := true

def complete : Readback := fun _ => true

def missingMie : Readback
  | .mie => false
  | _ => true

def observe (label : String) (s : State) (o : Readback := complete) : IO Unit := do
  let result := diagnose classify o sample.T sample.I s
  IO.println (s!"{label} mie_read={o .mie} covered={decide (Coverage classify o)}" ++
              s!" fetch_guard={decide (fetchable s)} cfg15_guard={decide (clearConfig s 15)}" ++
              s!" envelope={decide (BootEnvelope sample.T s)} entry={decide (Entry sample.T sample.I s)}" ++
              s!" result={repr result}")

#eval do
  let s := initial sample
  IO.println s!"mie assigned={repr (classify .mie)} required={repr (required .mie)}"
  observe "exact" s
  observe "missing mie" s missingMie
  observe "cfg15=0x80" (locked sample)
  observe "fetch=false" (inaccessible sample)
  observe "mie=0x80" { s with mie := 0x80 }
  observe "mstatus=0x200021800" { s with status := 0x200021800 }
  observe "mstatus=0xa00000000" { s with status := 0xa00000000 }
  observe "marchid=43" { s with marchid := 43 }
  observe "stackWrite=false" { s with stackWrite := false }
  observe "input[4095]=0" (replaceByte sample .input 4095 0)
  observe "scratch[0]=1" (replaceByte sample .scratch 0 1)
  observe "stack[0]=1" (replaceByte sample .stack 0 1)
  observe "prefix[0]=0" (replaceByte sample .code 0 0)

#print axioms checkBytes
#print axioms decidePage
#print axioms covered

#print axioms profile_shape
#print axioms controls_exact
#print axioms coverage_exact
#print axioms envelope_exact
#print axioms entry_exact
#print axioms diagnostic_exact
#print axioms admissible
#print axioms locked_rejected
#print axioms inaccessible_excluded
#print axioms mie_rejected
#print axioms mprv_rejected
#print axioms monitor_status_rejected
#print axioms marchid_rejected
#print axioms stack_rejected
#print axioms prefix_required
#print axioms image_required

end K02
