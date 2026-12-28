-- K0.11, what holds of the definitions, with a satisfying and a failing instance of each.
namespace K11

open K01 (Role Op Object)

theorem Part.mem_all (p : Part) : p ∈ Part.all := by
  cases p <;> try cases ‹Role›
  all_goals decide

theorem Client.mem_both (x : Client) : x ∈ [Client.A, .B] := by cases x <;> decide

theorem ReadKey.mem_both (k : ReadKey) : k ∈ [ReadKey.zero, .two] := by cases k <;> decide

theorem formed {t : Table} (h : GrantsFormed t) (x : Client) (k : ReadKey) (g : Nat × Nat)
    (at_ : t x k = some g) : g.1 < 256 ∧ g.2 < 256 :=
  h x x.mem_both k k.mem_both g at_

-- 1. One shared premise, three uses.

theorem accepted_split (T : Profile) (P : Policy) (C : Candidate) (I : Image) (s : State) :
    Accepted T P C I s ↔ Structural T none C I s ∧ Agrees P C := by
  constructor
  · rintro ⟨⟨checked, grants, store, data⟩, linked, entry⟩
    refine ⟨⟨checked, ?_, entry⟩, grants, store, data⟩
    rw [grants, store, data]; exact linked
  · rintro ⟨⟨checked, holds, entry⟩, grants, store, data⟩
    refine ⟨⟨checked, grants, store, data⟩, ?_, entry⟩
    rw [grants, store, data] at holds; exact holds

theorem diagnostic_split (T : Profile) (case : Case) (P : Policy) (C : Candidate) (I : Image)
    (s : State) : Diagnostic T case P C I s ↔
      Structural T none C I s ∧ C.grants = case.change P.table ∧ C.store = P.store ∧
        initial C.program = P.data := by
  constructor
  · rintro ⟨checked, grants, store, data, holds, entry⟩
    refine ⟨⟨checked, ?_, entry⟩, grants, store, data⟩
    rw [store, data]; exact holds
  · rintro ⟨⟨checked, holds, entry⟩, grants, store, data⟩
    refine ⟨checked, grants, store, data, ?_, entry⟩
    rw [store, data] at holds; exact holds

theorem fault_split (T : Profile) (case : Fault) (C : Candidate) (I : Image) (s : State) :
    FaultFixture T case C I s ↔ Structural T (some case) C I s ∧ ∃ P, Agrees P C := by
  constructor
  · rintro ⟨⟨P, checked, agrees⟩, holds, entry⟩
    exact ⟨⟨checked, holds, entry⟩, P, agrees⟩
  · rintro ⟨⟨checked, holds, entry⟩, P, agrees⟩
    exact ⟨⟨P, checked, agrees⟩, holds, entry⟩

-- 2. Every checked manifest, grant table and service variant has an instance.

theorem table_formed (P : Policy) : GrantsFormed P.table := by
  intro x _ k _ g at_
  unfold Policy.table at at_
  split at at_
  · cases at_; cases x <;> cases k <;> decide
  · cases at_

theorem change_formed (case : Case) {t : Table} (h : GrantsFormed t) :
    GrantsFormed (case.change t) := by
  intro x _ k _ g at_
  unfold Case.change at at_
  split at at_
  · cases at_; cases case <;> decide
  · exact formed h x k g at_

theorem grants_free {T : Profile} {C : Candidate} (h : Checked T C) (t : Table)
    (wf : GrantsFormed t) : Checked T { C with grants := t } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, wf⟩

-- Lay the parts out as declared and load RAM with the result.
def assemble (L : Layout) (bytes : Part → Bytes) : Image where
  byte a := (Part.all.find? fun p => decide (L.inside p a)).map fun p => pad (bytes p) (a - L.start p)
  page r := L.start (.page r)

def loaded (I : Image) : State where
  regs := K02.initial ⟨I.first .code, I.first .input, fun _ => 0, 0, false⟩
  ram a := (I.byte a).getD 0

theorem apart {f : Footprint} {L : Layout} (fits : Fits f L) {p q : Part} {a : Nat}
    (hp : L.inside p a) (hq : L.inside q a) : p = q := by
  apply Decidable.byContradiction
  intro other
  have := fits.2.2.1 p p.mem_all q q.mem_all other
  omega

theorem found_inside {L : Layout} {p : Part} {a : Nat}
    (found : Part.all.find? (fun p => decide (L.inside p a)) = some p) : L.inside p a := by
  have := List.find?_some found
  exact of_decide_eq_true this

theorem assemble_byte {f : Footprint} {L : Layout} (fits : Fits f L) (bytes : Part → Bytes)
    (p : Part) (a : Nat) (h : L.inside p a) :
    (assemble L bytes).byte a = some (pad (bytes p) (a - L.start p)) := by
  simp only [assemble]
  cases found : Part.all.find? (fun p => decide (L.inside p a)) with
  | none => exact absurd (decide_eq_true h) (List.find?_eq_none.mp found p p.mem_all)
  | some q =>
    cases apart fits h (found_inside found)
    rfl

theorem assemble_holds {f : Footprint} {L : Layout} (fits : Fits f L) (bytes : Part → Bytes)
    (short : ∀ p, (bytes p).length ≤ L.size p) : Holds L bytes (assemble L bytes) := by
  refine ⟨fun p => ⟨short p, fun j lt => ?_⟩, ?_, fun _ => rfl⟩
  · rw [assemble_byte fits bytes p _ ⟨Nat.le_add_right .., Nat.add_lt_add_left lt _⟩,
        Nat.add_sub_cancel_left]
  · intro a b at_
    simp only [assemble] at at_
    cases found : Part.all.find? (fun p => decide (L.inside p a)) with
    | none => rw [found] at at_; cases at_
    | some q => exact ⟨q, found_inside found⟩

theorem page_large {f : Footprint} {L : Layout} (fits : Fits f L) (r : K02.Region) :
    4096 ≤ L.size (.page r) :=
  fits.2.2.2.1 r (by cases r <;> decide)

theorem loaded_entry {f : Footprint} {L : Layout} (fits : Fits f L) {bytes : Part → Bytes}
    {I : Image} (holds : Holds L bytes I) (stack : bytes .stack = []) (scratch : bytes .scratch = []) :
    Entry I (loaded I) := by
  refine ⟨?_, fun a b at_ => by simp [loaded, at_]⟩
  have zero (r : K02.Region) (h : bytes (.page r) = []) (j : K02.Offset) :
      (I.byte (I.page r + j.val)).getD 0 = 0 := by
    rw [holds.2.2 r, (holds.1 (.page r)).2 j.val (Nat.lt_of_lt_of_le j.isLt (page_large fits r)), h]
    rfl
  let w : K02.Family := ⟨I.first .code, I.first .input, fun _ => 0, 0, false⟩
  have memory : (view I (loaded I)).memory = (K02.initial w).memory := by
    funext r j
    cases r
    · rfl
    · exact zero .scratch scratch j
    · exact zero .stack stack j
    · rfl
  have same : view I (loaded I) = K02.initial w :=
    congrArg (fun m => ({ K02.initial w with memory := m } : K02.State)) memory
  rw [same]
  exact (K02.admissible w).2

theorem content_short {T : Profile} (sized : Sized T) {C : Candidate} (h : Checked T C)
    (v : Option Fault) (p : Part) : (content T v C C.store C.grants (initial C.program) p).length ≤
      C.layout.size p := by
  by_cases own : ∀ x : Client, p ≠ .code x.role ∧ p ≠ .data x.role
  · exact Nat.le_trans (sized v C h p own) (h.2.2.2.1.2.1 p p.mem_all).1
  · have load := h.2.2.2.2.1
    cases p with
    | code r =>
      cases r with
      | A => exact (load .A (by decide)).1
      | B => exact (load .B (by decide)).1
      | S => exact absurd (fun x => by cases x <;> decide) own
    | data r =>
      cases r with
      | A => exact (load .A (by decide)).2.1
      | B => exact (load .B (by decide)).2.1
      | S => exact absurd (fun x => by cases x <;> decide) own
    | _ => exact absurd (fun x => by cases x <;> decide) own

theorem structural_exists {T : Profile} (sized : Sized T) {C : Candidate} (h : Checked T C)
    (v : Option Fault) : let I := assemble C.layout (content T v C C.store C.grants (initial C.program))
    Structural T v C I (loaded I) :=
  have fits := h.2.2.2.1
  have holds := assemble_holds fits _ (content_short sized h v)
  ⟨h, holds, loaded_entry fits holds rfl rfl⟩

-- The bound is written out, so that a stricter GrantsFormed would leave this without a proof.
theorem shared_free {T : Profile} (sized : Sized T) {C : Candidate} (h : Checked T C)
    (v : Option Fault) (t : Table) (wf : ∀ x k g, t x k = some g → g.1 < 256 ∧ g.2 < 256) :
    ∃ I s, Structural T v { C with grants := t } I s :=
  ⟨_, _, structural_exists sized (grants_free h t fun x _ k _ => wf x k) v⟩

-- 3. All three branches are inhabited, and production approval refuses two of them.

theorem branches {T : Profile} (sized : Sized T) {P : Policy} {C : Candidate} (h : Valid T P C) :
    (∃ I s, Accepted T P C I s) ∧
    (∀ case, ∃ I s, Diagnostic T case P { C with grants := case.change P.table } I s) ∧
    ∀ case, ∃ I s, FaultFixture T case C I s := by
  refine ⟨⟨_, _, (accepted_split ..).mpr ⟨structural_exists sized h.1 none, h.2⟩⟩, fun case => ?_,
    fun case => ⟨_, _, (fault_split ..).mpr ⟨structural_exists sized h.1 (some case), P, h.2⟩⟩⟩
  have ⟨I, s, holds⟩ := shared_free sized h.1 none (case.change P.table)
    (formed (change_formed case (table_formed P)))
  exact ⟨I, s, (diagnostic_split ..).mpr ⟨holds, rfl, h.2.2⟩⟩

theorem change_not_approved (case : Case) (t : Table) (P : Policy) : case.change t ≠ P.table := by
  intro same
  have here := congrFun (congrFun same .A) case.key
  unfold Case.change Policy.table at here
  rw [if_pos ⟨rfl, rfl⟩] at here
  split at here
  · cases case <;> cases here
  · cases here

theorem diagnostic_refused {T : Profile} {case : Case} {P P' : Policy} {C : Candidate} {I : Image}
    {s : State} (h : Diagnostic T case P C I s) : ¬ Valid T P' C := fun valid =>
  change_not_approved case P.table P' (h.2.1.symm.trans valid.2.1)

theorem pad_beyond {l : Bytes} {j : Nat} (h : l.length ≤ j) : pad l j = 0 := by
  unfold pad
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

-- Two contents that hold in one part of the same image are equal, zeros included.
theorem same_content {L : Layout} {bytes bytes' : Part → Bytes} {I : Image} (h : Holds L bytes I)
    (h' : Holds L bytes' I) (p : Part) (j : Nat) : pad (bytes p) j = pad (bytes' p) j := by
  by_cases lt : j < L.size p
  · exact Option.some.inj (((h.1 p).2 j lt).symm.trans ((h'.1 p).2 j lt))
  · have beyond := Nat.not_lt.mp lt
    rw [pad_beyond (Nat.le_trans (h.1 p).1 beyond), pad_beyond (Nat.le_trans (h'.1 p).1 beyond)]

theorem fault_refused {T : Profile} (distinct : Distinct T) {case : Fault} {P : Policy}
    {C : Candidate} {I : Image} {s : State} (h : FaultFixture T case C I s) : ¬ Linked T P C I := by
  intro linked
  have ⟨⟨_, valid⟩, holds, _⟩ := h
  have ⟨j, differ⟩ := distinct C.layout case valid.1.2.2.2.1
  exact differ (same_content holds linked (.code .S) j)

theorem images_apart {T : Profile} (faithful : Faithful T) {case : Case} {P P' : Policy}
    {C C' : Candidate} {I : Image} {s s' : State} (accepted : Accepted T P C I s)
    (diagnostic : Diagnostic T case P' C' I s') : C.layout ≠ C'.layout := by
  intro same
  have ⟨_, linked, _⟩ := accepted
  have ⟨checked, grants, _, _, holds, _⟩ := diagnostic
  rw [← same] at holds
  have tables := faithful.2 _ _ (table_formed P) checked.2.2.2.2.2
    fun j => same_content linked holds .grants j
  exact change_not_approved case P'.table P (grants.symm.trans tables.symm)

-- 4. Both directions of existence.

theorem accepted_supported {T : Profile} {P : Policy} {C : Candidate} {I : Image} {s : State}
    (h : Accepted T P C I s) : Supported T (deployed P C) :=
  have checked := h.1.1
  ⟨checked.2.2.2.1, checked.2.2.2.2.1, checked.2.2.1, h.1.2.2.2⟩

-- An image is determined by its manifest and policy.
theorem same_bytes {T : Profile} {P : Policy} {C : Candidate} {I I' : Image}
    (h : Linked T P C I) (h' : Linked T P C I') (a : Nat) : I.byte a = I'.byte a := by
  have inside {I I' : Image} (h : Linked T P C I) (h' : Linked T P C I') (b : UInt8)
      (at_ : I.byte a = some b) : I'.byte a = some b := by
    have ⟨p, low, high⟩ := h.2.1 a b at_
    have offset : C.layout.start p + (a - C.layout.start p) = a := by omega
    have here := (h.1 p).2 (a - C.layout.start p) (by omega)
    have there := (h'.1 p).2 (a - C.layout.start p) (by omega)
    rw [offset] at here there
    rw [there, ← here, at_]
  cases at_ : I.byte a with
  | some b => exact (inside h h' b at_).symm
  | none =>
    cases at' : I'.byte a with
    | none => rfl
    | some b => rw [inside h' h b at'] at at_; cases at_

theorem linked_unique {T : Profile} {P : Policy} {C : Candidate} {I I' : Image}
    (h : Linked T P C I) (h' : Linked T P C I') : I = I' := by
  cases I; cases I'
  congr 1
  · exact funext fun a => same_bytes h h' a
  · exact funext fun r => (h.2.2 r).trans (h'.2.2 r).symm

def Deployment.candidate (T : Profile) (d : Deployment) : Candidate where
  revision := T.revision
  subjects := [0, 1, 2]
  routes := [(0, 2), (1, 2)]
  access r op p := K01.allowed r op p.object
  layout := d.layout
  phase := d.phase
  slots := d.slots
  program := d.program
  store := d.policy.store
  grants := d.policy.table

def Deployment.build (T : Profile) (d : Deployment) : Candidate × Image :=
  let C := d.candidate T
  (C, assemble C.layout (content T none C C.store C.grants (initial C.program)))

theorem candidate_valid {T : Profile} {d : Deployment} (h : Supported T d) :
    Valid T d.policy (d.candidate T) :=
  ⟨⟨⟨rfl, rfl, fun _ _ _ _ _ _ => rfl⟩, rfl, h.2.2.1, h.1, h.2.1, table_formed d.policy⟩, rfl, rfl,
    h.2.2.2⟩

theorem buildable {T : Profile} (sized : Sized T) : Buildable T (Deployment.build T) loaded :=
  fun _ h => have valid := candidate_valid h
  ⟨rfl, (accepted_split ..).mpr ⟨structural_exists sized valid.1 none, valid.2⟩⟩

theorem supported_accepted {T : Profile} (sized : Sized T) {d : Deployment} (h : Supported T d) :
    ∃ C I s, deployed d.policy C = d ∧ Accepted T d.policy C I s :=
  ⟨_, _, _, buildable sized d h⟩

-- Entry generalises K0.2's. Take exactly its four pages at its four addresses.

def fourPages (T I : K02.Page) : Image where
  page := K02.start
  byte a :=
    if h : a - K02.base < 4096 ∧ K02.base ≤ a then some (T ⟨a - K02.base, h.1⟩)
    else if K02.base ≤ a ∧ a < K02.start .input then some 0
    else if h : a - K02.start .input < 4096 ∧ K02.start .input ≤ a then
      some (I ⟨a - K02.start .input, h.1⟩)
    else none

theorem four_code (T I : K02.Page) (j : K02.Offset) :
    (fourPages T I).byte (K02.start .code + j.val) = some (T j) := by
  have := j.isLt
  have h : K02.start .code + j.val - K02.base = j.val := by simp only [K02.start, K02.number]; omega
  simp only [fourPages, h]
  rw [dif_pos ⟨this, by simp only [K02.start, K02.number]; omega⟩]

theorem four_input (T I : K02.Page) (j : K02.Offset) :
    (fourPages T I).byte (K02.start .input + j.val) = some (I j) := by
  have := j.isLt
  have h : K02.start .input + j.val - K02.start .input = j.val := by omega
  simp only [fourPages, h]
  rw [dif_neg (by simp only [K02.start, K02.number]; omega),
      if_neg (by omega), dif_pos ⟨this, by omega⟩]

theorem four_zero (T I : K02.Page) (r : K02.Region) (h : r = .scratch ∨ r = .stack) (j : K02.Offset) :
    (fourPages T I).byte (K02.start r + j.val) = some 0 := by
  have := j.isLt
  simp only [fourPages]
  rw [dif_neg, if_pos] <;> rcases h with rfl | rfl <;> simp only [K02.start, K02.number] <;> omega

theorem four_byte (T I : K02.Page) (a : Nat) (b : UInt8) (h : (fourPages T I).byte a = some b) :
    ∃ (r : K02.Region) (j : K02.Offset), a = K02.start r + j.val := by
  have split_ (r : K02.Region) (lo : K02.start r ≤ a) (hi : a < K02.start r + 4096) :
      ∃ (r : K02.Region) (j : K02.Offset), a = K02.start r + j.val :=
    ⟨r, ⟨a - K02.start r, by omega⟩, by simp only; omega⟩
  by_cases below : a < K02.base
  · simp only [fourPages, K02.start, K02.number] at h
    rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega)] at h
    cases h
  · by_cases one : a < K02.start .scratch
    · exact split_ .code (by simp only [K02.start, K02.number] at *; omega)
        (by simp only [K02.start, K02.number] at *; omega)
    · by_cases two : a < K02.start .stack
      · exact split_ .scratch (by omega) (by simp only [K02.start, K02.number] at *; omega)
      · by_cases three : a < K02.start .input
        · exact split_ .stack (by omega) (by simp only [K02.start, K02.number] at *; omega)
        · by_cases four : a < K02.start .input + 4096
          · exact split_ .input (by omega) four
          · simp only [fourPages, K02.start, K02.number] at *
            rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega)] at h
            cases h

theorem entry_generalises (T I : K02.Page) (s : State) :
    Entry (fourPages T I) s ↔ K02.Entry T I (view (fourPages T I) s) := by
  have code : (fourPages T I).first .code = T := by
    funext j; exact congrArg (Option.getD · 0) (four_code T I j)
  have input : (fourPages T I).first .input = I := by
    funext j; exact congrArg (Option.getD · 0) (four_input T I j)
  unfold Entry
  rw [code, input]
  refine ⟨And.left, fun entry => ⟨entry, fun a b at_ => ?_⟩⟩
  obtain ⟨r, j, rfl⟩ := four_byte T I a b at_
  cases r with
  | code => rw [four_code] at at_; cases at_; exact entry.1.2.2.2.2.2.2.2.2 j
  | scratch => rw [four_zero T I _ (.inl rfl)] at at_; cases at_; exact (entry.2.2.2.2.2.2.2.2 j).1
  | stack => rw [four_zero T I _ (.inr rfl)] at at_; cases at_; exact (entry.2.2.2.2.2.2.2.2 j).2.1
  | input => rw [four_input] at at_; cases at_; exact (entry.2.2.2.2.2.2.2.2 j).2.2

theorem entry_envelope {I : Image} {s : State} (h : Entry I s) : Envelope I s := h.1.1

-- 5. The public minimum of user work.

theorem user_work {c : Costs} {b : Slot → Nat} (h : BudgetOK c b) (x : Client) :
    0 < c.demand.user ∧
    c.demand.user * c.hardware.ordinary ≤ b x.slot - c.demand.opening - c.demand.admission := by
  have := (h.2.1 x x.mem_both).1
  exact ⟨h.1, by omega⟩

-- A deadline set outside the guard does not wrap.
theorem deadline_fits {c : Costs} {b : Slot → Nat} (h : BudgetOK c b) (s : Slot) (now : Nat)
    (outside : now + c.demand.guard < 2 ^ 64) : now + b s + c.demand.transition < 2 ^ 64 := by
  have := (h.2.2 s (by cases s <;> decide)).1
  omega

-- 6. G(X), the cells of X with a matching grant.

theorem approved_iff_granted (P : Policy) (x : Client) (k : ReadKey) :
    Granted P.table x k ↔ P.approves x k = true := by
  unfold Granted Policy.table
  split
  · simp [*]
  · simp [*]

-- Everything else may differ: key 1, a key without a grant and the peer's row.
theorem unseen_free (t : Table) (x y : Client) (j : Fin 3) (v : Option UInt32) (D : Store)
    (unseen : ∀ k, y = x → j = ReadKey.cell k → ¬ Granted t x k) :
    Alike t x D (fun z i => if z = y ∧ i = j then v else D z i) := by
  intro k granted
  simp only
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact unseen k rfl rfl granted

-- Instances. Each failing one changes one thing in the example.
namespace Example

def clauses (T : Profile) (C : Candidate) : List Bool :=
  [decide (Shape C), decide (C.revision = T.revision), decide (BudgetOK T.costs C.slots),
   decide (Fits T.footprint C.layout), decide (Loadable C.layout C.program),
   decide (GrantsFormed C.grants)]

def resize (p : Part) (n : Nat) : Layout :=
  { layout with size := fun q => if q = p then n else layout.size q }

def slot (s : Slot) (n : Nat) : Candidate :=
  { production with slots := fun q => if q = s then n else production.slots q }

def reprogram (x : Client) (p : Program) : Candidate :=
  { production with program := fun y => if y = x then p else program y }

def regrant (x : Client) (k : ReadKey) (g : Nat × Nat) : Candidate :=
  { production with grants := fun y j => if y = x ∧ j = k then some g else production.grants y j }

-- A asks for the store.
def snoop : Candidate :=
  let access r op p := K01.allowed r op p.object || decide (r = .A ∧ op = .Read ∧ p = .store)
  { production with access := access }

-- Which clause of Checked refuses which candidate. All others hold.
theorem refused : [
    production,
    { production with subjects := [0, 1, 2, 3] },
    { production with routes := [(0, 2), (1, 2), (0, 1)] },
    snoop,
    { production with revision := 2 },
    slot .A 63, slot .serveB 24, slot .B 65,
    { production with layout := resize .text 4097 },
    { production with layout := resize .stack 4095 },
    { production with layout := resize (.data .S) 4 },
    reprogram .A { program .A with code := (program .A).code ++ [0] },
    reprogram .B { program .B with entry := layout.start (.code .B) + 4 },
    reprogram .B { program .B with code := [0x6f, 0, 0] },
    regrant .B .two (256, 2)].map (clauses profile) = [
    [true, true, true, true, true, true],
    [false, true, true, true, true, true],
    [false, true, true, true, true, true],
    [false, true, true, true, true, true],
    [true, false, true, true, true, true],
    [true, true, false, true, true, true],
    [true, true, false, true, true, true],
    [true, true, false, true, true, true],
    [true, true, true, false, true, true],
    [true, true, true, false, true, true],
    [true, true, true, false, true, true],
    [true, true, true, true, false, true],
    [true, true, true, true, false, true],
    [true, true, true, true, false, true],
    [true, true, true, true, true, false]] := by
  decide

theorem idle_refused : ¬ BudgetOK { costs with demand := { costs.demand with user := 0 } }
    production.slots := by decide

theorem valid : Valid profile policy production := ⟨matched_checked, rfl, rfl, rfl⟩

theorem valid_refused :
    ¬ Valid profile { policy with a2 := false } production ∧
    ¬ Valid profile { policy with store := fun x k =>
      if x = .A ∧ k = 0 then none else policy.store x k } production ∧
    ¬ Valid profile { policy with data := fun _ => [] } production ∧
    ∀ P, ¬ Valid profile P (regrant .B .two (1, 2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun P h => ?_⟩
  · exact absurd (congrFun (congrFun h.2.1 .A) .two) (by decide)
  · exact absurd (congrFun (congrFun h.2.2.1 .A) 0) (by decide)
  · exact absurd (congrFun h.2.2.2 .A) (by decide)
  · exact absurd (congrFun (congrFun h.2.1 .B) .two) (show some (1, 2) ≠ none by decide)

-- The obligations hold for the example profile, and each can fail.

theorem sized : Sized profile := by
  intro v C _ p own
  have grant (g : Option (Nat × Nat)) : (grantBytes g).length = 3 := by cases g <;> rfl
  have value (g : Option UInt32) : (valueBytes g).length = 5 := by cases g <;> rfl
  cases p with
  | code r =>
    cases r with
    | A => exact absurd rfl (own .A).1
    | B => exact absurd rfl (own .B).1
    | S => cases v with
      | none => exact (by decide : 1 ≤ 64)
      | some case => cases case <;> exact (by decide : 1 ≤ 64)
  | data r =>
    cases r with
    | A => exact absurd rfl (own .A).2
    | B => exact absurd rfl (own .B).2
    | S => exact Nat.le_refl 0
  | store => simp [content, profile, footprint, value]
  | grants => simp [content, profile, footprint, grant]
  | state | stack | scratch => exact Nat.le_refl 0
  | boot | text => exact (by decide : 4 ≤ 64)
  | fixed | input => exact (by decide : 1 ≤ 64)

theorem sized_fails : ¬ Sized { profile with text := fun _ => List.replicate 65 0 } := fun h =>
  absurd (h none production matched_checked .text (fun x => by cases x <;> decide)) (by decide)

theorem grant_injective {g g' : Option (Nat × Nat)} (h : ∀ n ∈ g, n.1 < 256 ∧ n.2 < 256)
    (h' : ∀ n ∈ g', n.1 < 256 ∧ n.2 < 256) (same : grantBytes g = grantBytes g') : g = g' := by
  cases g with
  | none => cases g' with
    | none => rfl
    | some n => cases same
  | some n => cases g' with
    | none => cases same
    | some n' =>
      have a := h n rfl
      have b := h' n' rfl
      simp only [grantBytes, List.cons.injEq, and_true, true_and] at same
      have one := congrArg UInt8.toNat same.1
      have two := congrArg UInt8.toNat same.2
      simp only [UInt8.toNat_ofNat'] at one two
      congr 1
      exact Prod.ext (by omega) (by omega)

theorem value_injective {v v' : Option UInt32} (same : valueBytes v = valueBytes v') : v = v' := by
  cases v with
  | none => cases v' with
    | none => rfl
    | some n => cases same
  | some n => cases v' with
    | none => cases same
    | some n' =>
      simp only [valueBytes, List.map, List.cons.injEq, and_true, true_and] at same
      obtain ⟨a, b, c, d⟩ := same
      have a := congrArg UInt8.toNat a
      have b := congrArg UInt8.toNat b
      have c := congrArg UInt8.toNat c
      have d := congrArg UInt8.toNat d
      simp only [UInt8.toNat_ofNat'] at a b c d
      have := n.toNat_lt
      have := n'.toNat_lt
      congr 1
      exact UInt32.toNat_inj.mp (by omega)

theorem faithful : Faithful profile := by
  have take (n : Nat) (l l' : Bytes) (all : ∀ j, pad l j = pad l' j) (short : l.length = n)
      (short' : l'.length = n) : l = l' := by
    apply List.ext_getElem (short.trans short'.symm)
    intro i h h'
    have := all i
    simp only [pad, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      List.getElem?_eq_getElem h', Option.getD_some] at this
    exact this
  have value (g : Option UInt32) : (valueBytes g).length = 5 := by cases g <;> rfl
  have grant (g : Option (Nat × Nat)) : (grantBytes g).length = 3 := by cases g <;> rfl
  constructor
  · intro D D' same
    have whole := take 30 _ _ same (by simp [profile, value]) (by simp [profile, value])
    simp only [profile] at whole
    have ⟨whole, b2⟩ := List.append_inj' whole ((value _).trans (value _).symm)
    have ⟨whole, b1⟩ := List.append_inj' whole ((value _).trans (value _).symm)
    have ⟨whole, b0⟩ := List.append_inj' whole ((value _).trans (value _).symm)
    have ⟨whole, a2⟩ := List.append_inj' whole ((value _).trans (value _).symm)
    have ⟨a0, a1⟩ := List.append_inj' whole ((value _).trans (value _).symm)
    funext x k
    match x, k with
    | .A, 0 => exact value_injective a0
    | .A, 1 => exact value_injective a1
    | .A, 2 => exact value_injective a2
    | .B, 0 => exact value_injective b0
    | .B, 1 => exact value_injective b1
    | .B, 2 => exact value_injective b2
  · intro G G' wf wf' same
    have whole := take 12 _ _ same (by simp [profile, grant]) (by simp [profile, grant])
    simp only [profile] at whole
    have ⟨whole, b2⟩ := List.append_inj' whole ((grant _).trans (grant _).symm)
    have ⟨whole, b0⟩ := List.append_inj' whole ((grant _).trans (grant _).symm)
    have ⟨a0, a2⟩ := List.append_inj' whole ((grant _).trans (grant _).symm)
    funext x k
    match x, k with
    | .A, .zero => exact grant_injective (formed wf .A .zero) (formed wf' .A .zero) a0
    | .A, .two => exact grant_injective (formed wf .A .two) (formed wf' .A .two) a2
    | .B, .zero => exact grant_injective (formed wf .B .zero) (formed wf' .B .zero) b0
    | .B, .two => exact grant_injective (formed wf .B .two) (formed wf' .B .two) b2

theorem faithful_fails : ¬ Faithful { profile with grantBytes := fun _ => [] } := fun h =>
  absurd (h.2 policy.table (fun _ _ => none) (table_formed policy) (fun _ _ _ _ _ no => by cases no)
    fun _ => rfl) fun same => absurd (congrFun (congrFun same .A) .zero) (by decide)

theorem distinct : Distinct profile := fun _ case _ =>
  ⟨0, match case with
    | .synchronous => (by decide : (4 : UInt8) ≠ 3)
    | .expiry => (by decide : (5 : UInt8) ≠ 3)⟩

theorem distinct_fails : ¬ Distinct { profile with service := fun _ _ => [3] } := fun h =>
  have ⟨_, differ⟩ := h layout .expiry matched_checked.2.2.2.1
  differ rfl

theorem priced : Priced costs := by unfold Priced; decide

theorem priced_fails : ¬ Priced { costs with demand := { costs.demand with service := 0 } } := by
  unfold Priced; decide

-- A trap routine of up to n instructions of one tick each.
def trapPaths (n : Nat) : Routine → List Event → Prop
  | .trap, run => ∃ m, m ≤ n ∧ run = List.replicate m (.took .instruction 1)
  | _, _ => False

def deployment : Deployment := deployed policy production

theorem supported : Supported profile deployment :=
  ⟨matched_checked.2.2.2.1, matched_checked.2.2.2.2.1, matched_checked.2.2.1, rfl⟩

theorem supported_fails : ¬ Supported profile { deployment with slots := (slot .A 63).slots } ∧
    ¬ Supported profile { deployment with policy := { policy with data := fun _ => [] } } :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd (congrFun h.2.2.2 .A) (by decide)⟩

theorem nonempty : Nonempty profile := ⟨_, supported⟩

-- Without user work no deployment is supported at all.
theorem nonempty_fails :
    ¬ Nonempty { profile with costs := { costs with demand := { costs.demand with user := 0 } } } :=
  fun ⟨_, h⟩ => absurd h.2.2.1.1 (by decide)

theorem ids : EnoughIds (fun _ => 2) (fun _ => 2) ∧ ¬ EnoughIds (fun _ => 1) (fun _ => 0) ∧
    ¬ EnoughIds (fun _ => 2) (fun _ => 3) := by decide

-- Change one byte of an image or of RAM.
def poke (I : Image) (a : Nat) (b : Option UInt8) : Image :=
  { I with byte := fun x => if x = a then b else I.byte x }

theorem poked (I : Image) (a : Nat) (b : Option UInt8) : (poke I a b).byte a = b := if_pos rfl

theorem linked_fails {T : Profile} {P : Policy} {C : Candidate} {I : Image} (h : Linked T P C I)
    (a : Nat) (b : Option UInt8) (other : b ≠ I.byte a) : ¬ Linked T P C (poke I a b) := fun h' =>
  other ((poked I a b).symm.trans (same_bytes h' h a))

def image : Image := (deployment.build profile).2

theorem image_accepted : Accepted profile policy production image (loaded image) :=
  buildable sized deployment supported |>.2

-- One byte of kernel text, one of zero fill and one in a guard.
theorem linked_bytes : ∀ change ∈ [(layout.start .text, some 0), (layout.start .state + 4095, some 1),
    (layout.start .boot + 4096, some 0)], ¬ Linked profile policy production (poke image change.1 change.2) := by
  intro change among
  refine linked_fails image_accepted.2.1 _ _ ?_
  revert change
  decide

-- The image does not hold what this policy approves, although it agrees with its manifest.
theorem linked_data : ¬ Linked profile { policy with data := fun _ => [] } production image := fun h =>
  absurd (same_content h image_accepted.2.1 (.data .A) 0) (by decide)

theorem builder_fails : ¬ Buildable profile
    (fun d => ((d.build profile).1, poke (d.build profile).2 (layout.start .text) (some 0)))
    loaded := fun h =>
  linked_bytes (layout.start .text, some 0) (by decide) (h deployment supported).2.2.1

def scribble (s : State) (a : Nat) (b : UInt8) : State :=
  { s with ram := fun x => if x = a then b else s.ram x }

theorem entry_fails : ¬ Entry image (scribble (loaded image) (layout.start .text) 0) ∧
    ¬ Entry image { loaded image with regs := { (loaded image).regs with mie := 0x80 } } := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (h.2 (layout.start .text) 0x73 (by decide)) (by decide)
  · exact absurd h.1.2.2.2.2.1.1 (by decide)

theorem envelope_fails :
    ¬ Envelope image { loaded image with regs := { (loaded image).regs with fetch := false } } :=
  fun h => by cases h.1

-- A service byte of no variant leaves nothing Structural.
theorem structural_fails (v : Option Fault) (s : State) :
    ¬ Structural profile v production (poke image (layout.start (.code .S)) (some 9)) s := by
  rintro ⟨_, holds, _⟩
  have here := (holds.1 (.code .S)).2 0 (by decide)
  rw [show production.layout.start (.code .S) + 0 = layout.start (.code .S) from rfl, poked] at here
  cases v with
  | none => exact absurd here (by decide)
  | some case => cases case <;> exact absurd here (by decide)

theorem diagnostic : ∃ I s, Diagnostic profile .six policy (mismatched .six) I s :=
  (branches sized valid).2.1 .six

-- No change, and both changes at once.
theorem diagnostic_fails (case : Case) (I : Image) (s : State) :
    ¬ Diagnostic profile case policy production I s ∧
    ¬ Diagnostic profile case policy
      { production with grants := Case.six.change (Case.seven.change policy.table) } I s := by
  constructor <;> intro h
  · exact change_not_approved case policy.table policy h.2.1.symm
  · have here := congrFun (congrFun h.2.1 .A)
    cases case
    · exact absurd (here .two) (by decide)
    · exact absurd (here .zero) (by decide)

-- The production image, and a manifest that no policy approves.
theorem fault_fails (case : Fault) (I : Image) (s : State) :
    ¬ FaultFixture profile case production image s ∧
    ¬ FaultFixture profile case (mismatched .six) I s :=
  ⟨fun h => fault_refused distinct h image_accepted.2.1,
   fun ⟨⟨P, _, agrees⟩, _⟩ => change_not_approved .six policy.table P agrees.1⟩

-- G(A) here is cells 0 and 2 of A. The stores differ in all four others.
def other : Store
  | .A, 1 => none
  | .A, k => policy.store .A k
  | .B, _ => some 99

theorem alike : Alike policy.table .A policy.store other ∧ ¬ Alike policy.table .B policy.store other ∧
    (∀ k, policy.store .B k ≠ other .B k) ∧ policy.store .A 1 ≠ other .A 1 := by
  refine ⟨fun k _ => by cases k <;> rfl, fun h => ?_, by decide, by decide⟩
  exact absurd (h .zero ((approved_iff_granted ..).mpr rfl)) (by decide)

theorem alike_empty (x : Client) (D D' : Store) : Alike (fun _ _ => none) x D D' :=
  fun _ no => by cases no

-- The mismatched grant of case 6 takes A's cell 0 out of G(A).
theorem mismatch_unseen : ¬ Granted (mismatched .six).grants .A .zero := by
  unfold Granted; decide

-- Runs. A step of the toy machine advances the PC and takes cost ticks.
def beat (cost : Nat) : Event := .took .instruction cost

theorem steady {run : List Event} (all : ∀ e ∈ run, e = beat 1) : Env costs.hardware run := by
  refine ⟨fun e at_ => ?_, fun before span after eq long => ?_⟩
  · rw [all e at_]; exact (by decide : 1 ≤ 2)
  · cases span with
    | nil => exact absurd long (by decide)
    | cons e rest =>
      have := all e (by rw [eq]; simp)
      rw [this]; exact Nat.le_add_right 1 _

theorem env_fails : ¬ Env costs.hardware [beat 3] ∧ ¬ Env costs.hardware [.outside] ∧
    ¬ Env costs.hardware (List.replicate 2 (beat 0)) :=
  ⟨fun h => absurd (h.1 _ (.head _)) (by exact (by decide : ¬ 3 ≤ 2)), fun h => h.1 _ (.head _),
   fun h => absurd (h.2 [] _ [] (List.append_nil _).symm (Nat.le_refl 2)) (by decide)⟩

theorem ticks_steady (n : Nat) : ticks (List.replicate n (beat 1)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ticks, ih]; exact Nat.add_comm 1 n

theorem derived : Derived costs (trapPaths 3) := by
  intro r run path _
  cases r <;> try exact path.elim
  obtain ⟨m, le, rfl⟩ := path
  exact Nat.le_trans (Nat.le_of_eq (ticks_steady m)) le

theorem derived_fails : ¬ Derived costs (trapPaths 4) := fun h =>
  absurd (h .trap (List.replicate 4 (beat 1)) ⟨4, Nat.le_refl 4, rfl⟩
    (steady fun _ at_ => List.eq_of_mem_replicate at_)) (by decide)

def advance (s : State) : State := { s with regs := { s.regs with pc := s.regs.pc + 4 } }

def toy (ready : State → Prop) (cost : Nat) (s : State) (e : Event) (t : State) : Prop :=
  ready s ∧ e = beat cost ∧ t = advance s

def second (_ : Slot) (s : State) : Prop := s.regs.pc = 0x80000008

theorem entry_pc {T : Profile} {v : Option Fault} {C : Candidate} {I : Image} {s : State}
    (h : Structural T v C I s) : s.regs.pc = 0x80000000 := h.2.2.1.1.2.2.2.2.1

-- Until it opens, the toy boot is at its start, one step in or at the opening.
theorem toy_runs {s t : State} {run : List Event}
    (h : Run (fun a e b => ¬ second .A a ∧ toy (fun _ => True) 1 a e b) s run t)
    (start : s.regs.pc = 0x80000000) :
    (run = [] ∧ t = s) ∨ (run = [beat 1] ∧ t = advance s) ∨ (run = [beat 1, beat 1] ∧ second .A t) := by
  have two : second .A (advance (advance s)) := by
    change s.regs.pc + 4 + 4 = 0x80000008; rw [start]; decide
  induction h with
  | stop => exact .inl ⟨rfl, rfl⟩
  | next _ step ih =>
    obtain ⟨quiet, _, rfl, rfl⟩ := step
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, opens⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, two⟩)
    · exact absurd opens quiet

theorem beats (n : Nat) : Env costs.hardware (List.replicate n (beat 1)) :=
  steady fun _ at_ => List.eq_of_mem_replicate at_

theorem boots : BoundedBoot profile (toy (fun _ => True) 1) second := by
  refine ⟨beats 0, fun v C I s h run t path _ => ?_⟩
  rcases toy_runs path (entry_pc h) with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, opens⟩
  · exact ⟨by decide, fun _ => ⟨beat 1, _, ⟨trivial, rfl, rfl⟩, beats 1⟩⟩
  · exact ⟨by decide, fun _ => ⟨beat 1, _, ⟨trivial, rfl, rfl⟩, beats 2⟩⟩
  · exact ⟨by decide, fun no => absurd opens no⟩

theorem starts (T : Profile) (sized : Sized T) (C : Candidate) (h : Checked T C) :
    ∃ I s, Structural T none C I s ∧ s.regs.pc = 0x80000000 :=
  ⟨_, _, structural_exists sized h none, rfl⟩

theorem early {s : State} (pc : s.regs.pc = 0x80000000) : ¬ second .A s ∧ ¬ second .A (advance s) := by
  constructor
  · intro h; exact absurd (pc.symm.trans h) (by decide)
  · intro h; have h : s.regs.pc + 4 = 0x80000008 := h; rw [pc] at h; exact absurd h (by decide)

def hurried : Profile := { profile with costs := { costs with
  software := fun | .boot => 1 | r => costs.software r } }

theorem slow_fails : ¬ BoundedBoot hurried (toy (fun _ => True) 1) second := fun boot => by
  obtain ⟨I, s, h, pc⟩ := starts hurried sized production matched_checked
  exact absurd (boot.2 none production I s h _ _
    (.next (.next (.stop s) ⟨(early pc).1, trivial, rfl, rfl⟩) ⟨(early pc).2, trivial, rfl, rfl⟩) (beats 2)).1 (by decide)

theorem stuck_fails : ¬ BoundedBoot profile (toy (fun s => s.regs.pc ≠ 0x80000004) 1) second :=
  fun boot => by
  obtain ⟨I, s, h, pc⟩ := starts profile sized production matched_checked
  obtain ⟨_, _, ⟨go, _⟩, _⟩ := (boot.2 none production I s h _ _
    (.next (.stop s) ⟨(early pc).1, fun at_ => absurd (pc.symm.trans at_) (by decide), rfl, rfl⟩) (beats 1)).2 (early pc).2
  exact go (by change s.regs.pc + 4 = 0x80000004; rw [pc]; decide)

theorem frozen_fails : ¬ BoundedBoot profile (toy (fun _ => True) 0) second := fun boot => by
  obtain ⟨I, s, h, pc⟩ := starts profile sized production matched_checked
  have env : Env costs.hardware [beat 0] := by
    refine ⟨fun e at_ => ?_, fun before span after eq long => ?_⟩
    · rw [List.mem_singleton.mp at_]; exact Nat.zero_le _
    · have := congrArg List.length eq
      simp only [List.length_append, List.length_singleton] at this
      have long : 2 ≤ span.length := long
      omega
  obtain ⟨e, _, ⟨_, rfl, _⟩, more⟩ := (boot.2 none production I s h _ _
    (.next (.stop s) ⟨(early pc).1, trivial, rfl, rfl⟩) env).2 (early pc).2
  exact absurd (more.2 [] _ [] (List.append_nil _).symm (Nat.le_refl 2)) (by decide)

-- This boot reads the key of A's first grant and stops unless it is 0.
theorem picky_fails : ¬ BoundedBoot profile
    (toy (fun s => s.ram (layout.start .grants + 2) = 0) 1) second := fun boot => by
  obtain ⟨I, s, h, pc⟩ := starts profile sized (mismatched .six) mismatched_checked
  obtain ⟨_, _, ⟨go, _⟩, _⟩ := (boot.2 none _ I s h [] s (.stop s) (beats 0)).2 (early pc).1
  have held := h.2.2.2 _ _ ((h.2.1.1 .grants).2 2 (by decide))
  exact absurd (held.symm.trans go) (by decide)

theorem stall_fails (step : State → Event → State → Prop) (opens : Slot → State → Prop) :
    ¬ BoundedBoot { profile with costs := { costs with
      hardware := { costs.hardware with stall := 0 } } } step opens := fun boot =>
  absurd (boot.1.2 [] [] [] rfl (Nat.le_refl 0)) (by decide)

end Example

#print axioms mismatched_checked
#print axioms Part.mem_all
#print axioms Client.mem_both
#print axioms ReadKey.mem_both
#print axioms formed
#print axioms accepted_split
#print axioms diagnostic_split
#print axioms fault_split
#print axioms table_formed
#print axioms change_formed
#print axioms grants_free
#print axioms apart
#print axioms found_inside
#print axioms assemble_byte
#print axioms assemble_holds
#print axioms page_large
#print axioms loaded_entry
#print axioms content_short
#print axioms structural_exists
#print axioms shared_free
#print axioms branches
#print axioms change_not_approved
#print axioms diagnostic_refused
#print axioms pad_beyond
#print axioms same_content
#print axioms fault_refused
#print axioms images_apart
#print axioms accepted_supported
#print axioms same_bytes
#print axioms linked_unique
#print axioms candidate_valid
#print axioms buildable
#print axioms supported_accepted
#print axioms four_code
#print axioms four_input
#print axioms four_zero
#print axioms four_byte
#print axioms entry_generalises
#print axioms entry_envelope
#print axioms user_work
#print axioms deadline_fits
#print axioms approved_iff_granted
#print axioms unseen_free
#print axioms Example.refused
#print axioms Example.idle_refused
#print axioms Example.valid
#print axioms Example.valid_refused
#print axioms Example.sized
#print axioms Example.sized_fails
#print axioms Example.grant_injective
#print axioms Example.value_injective
#print axioms Example.faithful
#print axioms Example.faithful_fails
#print axioms Example.distinct
#print axioms Example.distinct_fails
#print axioms Example.priced
#print axioms Example.priced_fails
#print axioms Example.supported
#print axioms Example.supported_fails
#print axioms Example.nonempty
#print axioms Example.nonempty_fails
#print axioms Example.ids
#print axioms Example.poked
#print axioms Example.linked_fails
#print axioms Example.image_accepted
#print axioms Example.linked_bytes
#print axioms Example.linked_data
#print axioms Example.builder_fails
#print axioms Example.entry_fails
#print axioms Example.envelope_fails
#print axioms Example.structural_fails
#print axioms Example.diagnostic
#print axioms Example.diagnostic_fails
#print axioms Example.fault_fails
#print axioms Example.alike
#print axioms Example.alike_empty
#print axioms Example.mismatch_unseen
#print axioms Example.steady
#print axioms Example.env_fails
#print axioms Example.ticks_steady
#print axioms Example.derived
#print axioms Example.derived_fails
#print axioms Example.entry_pc
#print axioms Example.toy_runs
#print axioms Example.beats
#print axioms Example.early
#print axioms Example.boots
#print axioms Example.starts
#print axioms Example.slow_fails
#print axioms Example.stuck_fails
#print axioms Example.frozen_fails
#print axioms Example.picky_fails
#print axioms Example.stall_fails

end K11
