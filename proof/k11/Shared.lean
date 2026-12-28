-- K0.11, the definitions shared by every later step (contract v0.5.1).
-- No build, proof, certificate, checker's answer or boot is an input.
namespace K11

open K01 (Role Op Object)

abbrev Bytes := List UInt8

inductive Client where
  | A | B
  deriving DecidableEq, Repr

-- The two keys that can be granted. Key 1 never is.
inductive ReadKey where
  | zero | two
  deriving DecidableEq, Repr

def Client.role : Client → Role
  | .A => .A
  | .B => .B

def Client.number : Client → Nat
  | .A => 0
  | .B => 1

def ReadKey.number : ReadKey → Nat
  | .zero => 0
  | .two => 2

def ReadKey.cell : ReadKey → Fin 3
  | .zero => 0
  | .two => 2

abbrev Store := Client → Fin 3 → Option UInt32
-- A candidate can write down any pair (tenant, key), matching or not.
abbrev Table := Client → ReadKey → Option (Nat × Nat)

-- The reviewed intent: the grants, the store and each client's initial data.
-- It has no way to say (B,2) or a mismatched pair.
structure Policy where
  a0 : Bool
  a2 : Bool
  b0 : Bool
  store : Store
  data : Client → Bytes

def Policy.approves (P : Policy) : Client → ReadKey → Bool
  | .A, .zero => P.a0
  | .A, .two => P.a2
  | .B, .zero => P.b0
  | .B, .two => false

def matching (x : Client) (k : ReadKey) : Nat × Nat := (x.number, k.number)

def Policy.table (P : Policy) : Table := fun x k =>
  if P.approves x k then some (matching x k) else none

-- Memory. Each part belongs to one object of K0.1.
inductive Part where
  | boot | text | fixed | state | stack | scratch | input | store | grants
  | code (r : Role) | data (r : Role)
  deriving DecidableEq, Repr

def Part.all : List Part :=
  [.boot, .text, .fixed, .state, .stack, .scratch, .input, .store, .grants,
   .code .A, .code .B, .code .S, .data .A, .data .B, .data .S]

def Part.object : Part → Object
  | .code r => .Code r
  | .data r => .Data r
  | .store => .Store
  | .grants => .Grants
  | _ => .Kernel

def Part.isWindow (p : Part) : Bool :=
  [Role.A, .B, .S].any fun r => [Op.Read, .Write, .Execute].any fun op => K01.allowed r op p.object

-- The pages that K0.2 observes.
def Part.page : K02.Region → Part
  | .code => .boot
  | .scratch => .scratch
  | .stack => .stack
  | .input => .input

structure Layout where
  start : Part → Nat
  size : Part → Nat

abbrev Layout.inside (L : Layout) (p : Part) (a : Nat) := L.start p ≤ a ∧ a < L.start p + L.size p

structure Footprint where
  need : Part → Nat
  align : Nat
  guard : Nat

abbrev Fits (f : Footprint) (L : Layout) : Prop :=
  L.start .boot = K02.base ∧
  (∀ p ∈ Part.all, f.need p ≤ L.size p ∧ L.start p % f.align = 0 ∧
    K02.base ≤ L.start p ∧ L.start p + L.size p ≤ K02.fdt) ∧
  (∀ p ∈ Part.all, ∀ q ∈ Part.all, p ≠ q →
    L.start p + L.size p + f.guard ≤ L.start q ∨ L.start q + L.size q + f.guard ≤ L.start p) ∧
  (∀ r ∈ [K02.Region.code, .scratch, .stack, .input], 4096 ≤ L.size (.page r)) ∧
  (∀ p ∈ Part.all, p.isWindow = true →
    8 ≤ L.size p ∧ L.size p = 2 ^ (L.size p).log2 ∧ L.start p % L.size p = 0)

-- Costs. Only the hardware part may be assumed, by Env.
structure Hardware where
  instruction : Nat
  access : Nat
  timer : Nat
  delivery : Nat
  pending : Nat
  stall : Nat

inductive Routine where
  | boot | trap | switch | reset | service | cleanup

structure Demand where
  opening : Nat
  admission : Nat
  user : Nat
  service : Nat
  transition : Nat
  guard : Nat

structure Costs where
  hardware : Hardware
  software : Routine → Nat
  demand : Demand

inductive Operation where
  | instruction | access | timer | delivery

def Hardware.bound (h : Hardware) : Operation → Nat
  | .instruction => h.instruction
  | .access => h.access
  | .timer => h.timer
  | .delivery => h.delivery

-- An outside event is a foreign write, a reset or a hardware failure.
inductive Event where
  | outside
  | took (o : Operation) (ticks : Nat)

def Event.ticks : Event → Nat
  | .outside => 0
  | .took _ t => t

def ticks : List Event → Nat
  | [] => 0
  | e :: run => e.ticks + ticks run

def Event.within (h : Hardware) : Event → Prop
  | .outside => False
  | .took o t => t ≤ h.bound o

def Env (h : Hardware) (run : List Event) : Prop :=
  (∀ e ∈ run, e.within h) ∧
  ∀ before span after, run = before ++ span ++ after → h.stall ≤ span.length → 1 ≤ ticks span

inductive Slot where
  | A | serveA | B | serveB
  deriving DecidableEq, Repr

def Client.slot : Client → Slot
  | .A => .A
  | .B => .B

def Client.service : Client → Slot
  | .A => .serveA
  | .B => .serveB

-- One ordinary user instruction at worst-case cost.
def Hardware.ordinary (h : Hardware) := h.instruction + h.access

abbrev BudgetOK (c : Costs) (b : Slot → Nat) : Prop :=
  0 < c.demand.user ∧
  (∀ x ∈ [Client.A, .B],
    c.demand.opening + c.demand.admission + c.demand.user * c.hardware.ordinary ≤ b x.slot ∧
    c.demand.service ≤ b x.service) ∧
  ∀ s ∈ [Slot.A, .serveA, .B, .serveB],
    b s + c.demand.transition ≤ c.demand.guard ∧ b s + c.demand.guard < 2 ^ 64

-- Each client needs two identifiers and enough for its longest release history.
abbrev EnoughIds (limit history : Client → Nat) : Prop :=
  ∀ x ∈ [Client.A, .B], 2 ≤ limit x ∧ history x ≤ limit x

structure Program where
  code : Bytes
  data : Bytes
  entry : Nat

-- The candidate can claim anything, a fourth subject or another route too.
structure Candidate where
  revision : Nat
  subjects : List Nat
  routes : List (Nat × Nat)
  access : Role → Op → Part → Bool
  layout : Layout
  phase : Slot
  slots : Slot → Nat
  program : Client → Program
  store : Store
  grants : Table

inductive Fault where
  | synchronous | expiry
  deriving DecidableEq, Repr

-- The trusted, versioned profile. A candidate chooses none of it.
-- The service without a fault is the production one.
structure Profile where
  revision : Nat
  costs : Costs
  footprint : Footprint
  boot : Layout → Bytes
  text : Layout → Bytes
  fixed : Layout → Bytes
  service : Option Fault → Layout → Bytes
  manifest : Candidate → Bytes
  storeBytes : Store → Bytes
  grantBytes : Table → Bytes

abbrev Shape (C : Candidate) : Prop :=
  C.subjects = [0, 1, 2] ∧ C.routes = [(0, 2), (1, 2)] ∧
  ∀ r ∈ [Role.A, .B, .S], ∀ op ∈ [Op.Read, .Write, .Execute], ∀ p ∈ Part.all,
    C.access r op p = K01.allowed r op p.object

abbrev Loadable (L : Layout) (program : Client → Program) : Prop :=
  ∀ x ∈ [Client.A, .B],
    (program x).code.length ≤ L.size (.code x.role) ∧
    (program x).data.length ≤ L.size (.data x.role) ∧
    (program x).entry % 4 = 0 ∧ L.start (.code x.role) ≤ (program x).entry ∧
    (program x).entry + 4 ≤ L.start (.code x.role) + (program x).code.length

-- The shared premise on grants. It must not compare a grant with its request.
abbrev GrantsFormed (t : Table) : Prop :=
  ∀ x ∈ [Client.A, .B], ∀ k ∈ [ReadKey.zero, .two], ∀ g ∈ t x k,
    g.1 < 256 ∧ g.2 < 256

abbrev Checked (T : Profile) (C : Candidate) : Prop :=
  Shape C ∧ C.revision = T.revision ∧ BudgetOK T.costs C.slots ∧ Fits T.footprint C.layout ∧
  Loadable C.layout C.program ∧ GrantsFormed C.grants

def initial (program : Client → Program) : Client → Bytes := fun x => (program x).data

-- A policy fixes no client code, entry address, layout, phase or slot length.
def Agrees (P : Policy) (C : Candidate) : Prop :=
  C.grants = P.table ∧ C.store = P.store ∧ initial C.program = P.data

def Valid (T : Profile) (P : Policy) (C : Candidate) : Prop := Checked T C ∧ Agrees P C

-- What K0.4 reads out of an image file, and where K0.2's four pages start.
structure Image where
  byte : Nat → Option UInt8
  page : K02.Region → Nat

def content (T : Profile) (v : Option Fault) (C : Candidate) (D : Store) (G : Table)
    (data : Client → Bytes) : Part → Bytes
  | .boot => T.boot C.layout
  | .text => T.text C.layout
  | .fixed => T.fixed C.layout
  | .state | .stack | .scratch | .data .S => []
  | .input => T.manifest C
  | .store => T.storeBytes D
  | .grants => T.grantBytes G
  | .code .A => (C.program .A).code
  | .code .B => (C.program .B).code
  | .code .S => T.service v C.layout
  | .data .A => data .A
  | .data .B => data .B

-- A part holds its content, then zeros.
def pad (l : Bytes) (j : Nat) : UInt8 := l.getD j 0

def Holds (L : Layout) (bytes : Part → Bytes) (I : Image) : Prop :=
  (∀ p, (bytes p).length ≤ L.size p ∧
    ∀ j, j < L.size p → I.byte (L.start p + j) = some (pad (bytes p) j)) ∧
  (∀ a b, I.byte a = some b → ∃ p, L.inside p a) ∧
  ∀ r, I.page r = L.start (.page r)

-- Store, grants and initial data come from the policy here, and from C in Structural.
def Linked (T : Profile) (P : Policy) (C : Candidate) (I : Image) : Prop :=
  Holds C.layout (content T none C P.store P.table P.data) I

-- K0.2's registers and device fields, with all of RAM. The memory field
-- inside regs is unused, since view replaces it. K0.2's four access flags
-- speak of whole parts here: all of boot, scratch and stack.
structure State where
  regs : K02.State
  ram : Nat → UInt8

def view (I : Image) (s : State) : K02.State :=
  { s.regs with memory := fun r j => s.ram (I.page r + j.val) }

def Image.first (I : Image) (r : K02.Region) : K02.Page := fun j =>
  (I.byte (I.page r + j.val)).getD 0

def Entry (I : Image) (s : State) : Prop :=
  K02.Entry (I.first .code) (I.first .input) (view I s) ∧ ∀ a b, I.byte a = some b → s.ram a = b

def Envelope (I : Image) (s : State) : Prop :=
  K02.BootEnvelope (I.first .code) (view I s)

def Accepted (T : Profile) (P : Policy) (C : Candidate) (I : Image) (s : State) : Prop :=
  Valid T P C ∧ Linked T P C I ∧ Entry I s

def Structural (T : Profile) (v : Option Fault) (C : Candidate) (I : Image) (s : State) : Prop :=
  Checked T C ∧ Holds C.layout (content T v C C.store C.grants (initial C.program)) I ∧ Entry I s

-- Read-matrix cases 6 and 7. One slot of A gets a well-formed grant for A's other key.
inductive Case where
  | six | seven
  deriving DecidableEq, Repr

def Case.key : Case → ReadKey
  | .six => .zero
  | .seven => .two

def Case.grant : Case → Nat × Nat
  | .six => matching .A .two
  | .seven => matching .A .zero

def Case.change (case : Case) (t : Table) : Table := fun x k =>
  if x = .A ∧ k = case.key then some case.grant else t x k

def Diagnostic (T : Profile) (case : Case) (P : Policy) (C : Candidate) (I : Image) (s : State) :
    Prop :=
  Checked T C ∧ C.grants = case.change P.table ∧ C.store = P.store ∧ initial C.program = P.data ∧
  Holds C.layout (content T none C P.store C.grants P.data) I ∧ Entry I s

def FaultFixture (T : Profile) (case : Fault) (C : Candidate) (I : Image) (s : State) : Prop :=
  (∃ P, Valid T P C) ∧
  Holds C.layout (content T (some case) C C.store C.grants (initial C.program)) I ∧ Entry I s

structure Deployment where
  policy : Policy
  layout : Layout
  phase : Slot
  slots : Slot → Nat
  program : Client → Program

def Supported (T : Profile) (d : Deployment) : Prop :=
  Fits T.footprint d.layout ∧ Loadable d.layout d.program ∧ BudgetOK T.costs d.slots ∧
  initial d.program = d.policy.data

def deployed (P : Policy) (C : Candidate) : Deployment :=
  ⟨P, C.layout, C.phase, C.slots, C.program⟩

-- G(X). A mismatched grant gives access to nothing.
def Granted (t : Table) (x : Client) (k : ReadKey) : Prop := t x k = some (matching x k)

def Alike (t : Table) (x : Client) (D D' : Store) : Prop :=
  ∀ k, Granted t x k → D x k.cell = D' x k.cell

-- Obligations of later rows.
def Sized (T : Profile) : Prop := ∀ v C, Checked T C → ∀ p,
  (∀ x : Client, p ≠ .code x.role ∧ p ≠ .data x.role) →
  (content T v C C.store C.grants (initial C.program) p).length ≤ T.footprint.need p

def Faithful (T : Profile) : Prop :=
  (∀ D D', (∀ j, pad (T.storeBytes D) j = pad (T.storeBytes D') j) → D = D') ∧
  ∀ G G', GrantsFormed G → GrantsFormed G' →
    (∀ j, pad (T.grantBytes G) j = pad (T.grantBytes G') j) → G = G'

def Distinct (T : Profile) : Prop := ∀ L case, Fits T.footprint L →
  ∃ j, pad (T.service (some case) L) j ≠ pad (T.service none L) j

def Priced (c : Costs) : Prop :=
  let turn := c.software .trap + c.software .switch
  turn ≤ c.demand.opening ∧ turn ≤ c.demand.admission ∧
  turn + c.software .reset + c.software .service + c.software .trap + c.software .cleanup ≤
    c.demand.service ∧
  c.hardware.pending + c.hardware.delivery + turn ≤ c.demand.transition

-- paths r holds the runs of the linked code of routine r, finished or not.
def Derived (c : Costs) (paths : Routine → List Event → Prop) : Prop :=
  ∀ r run, paths r run → Env c.hardware run → ticks run ≤ c.software r

def Buildable (T : Profile) (build : Deployment → Candidate × Image) (load : Image → State) : Prop :=
  ∀ d, Supported T d → let (C, I) := build d
    deployed d.policy C = d ∧ Accepted T d.policy C I (load I)

def Nonempty (T : Profile) : Prop := ∃ d, Supported T d

inductive Run (step : State → Event → State → Prop) : State → List Event → State → Prop where
  | stop (s : State) : Run step s [] s
  | next {s t u : State} {run : List Event} {e : Event} :
      Run step s run t → step t e u → Run step s (run ++ [e]) u

-- A run counts until it first reaches the opening.
def BoundedBoot (T : Profile) (step : State → Event → State → Prop) (opens : Slot → State → Prop) :
    Prop :=
  Env T.costs.hardware [] ∧
  ∀ v C I s, Structural T v C I s → ∀ run t,
    Run (fun a e b => ¬ opens C.phase a ∧ step a e b) s run t → Env T.costs.hardware run →
    ticks run ≤ T.costs.software .boot ∧
    (¬ opens C.phase t → ∃ e u, step t e u ∧ Env T.costs.hardware (run ++ [e]))

-- A small profile, only to exercise the definitions. No number is a proposal.
namespace Example

def place : Part → Nat
  | .boot => 0 | .text => 1 | .fixed => 2 | .state => 3 | .stack => 4 | .scratch => 5
  | .input => 6 | .store => 7 | .grants => 8 | .code .A => 9 | .code .B => 10 | .code .S => 11
  | .data .A => 12 | .data .B => 13 | .data .S => 14

-- A part of 4096 bytes has exactly the guard of 4096 bytes behind it.
def layout : Layout where
  start p := K02.base + 0x2000 * place p
  size
    | .code .A | .code .B => 8
    | _ => 4096

def footprint : Footprint where
  need
    | .state | .stack | .scratch | .data _ | .code .A | .code .B => 0
    | _ => 64
  align := 16
  guard := 4096

-- Every bound is met exactly: 7 + 7 + 10 * 5 = 64 and 64 + 12 = 76.
def costs : Costs where
  hardware := { instruction := 2, access := 3, timer := 1, delivery := 4, pending := 1, stall := 2 }
  software
    | .boot => 2 | .trap => 3 | .switch => 4 | .reset => 2 | .service => 10 | .cleanup => 3
  demand := { opening := 7, admission := 7, user := 10, service := 25, transition := 12, guard := 76 }

def grantBytes : Option (Nat × Nat) → Bytes
  | none => [0, 0, 0]
  | some (tenant, key) => [1, UInt8.ofNat tenant, UInt8.ofNat key]

def valueBytes : Option UInt32 → Bytes
  | none => [0, 0, 0, 0, 0]
  | some v => 1 :: [1, 256, 65536, 16777216].map fun unit => UInt8.ofNat (v.toNat / unit)

def profile : Profile where
  revision := 1
  costs := costs
  footprint := footprint
  boot _ := [0x13, 0, 0, 0]
  text _ := [0x73, 0, 0, 0]
  fixed _ := [2]
  service
    | none, _ => [3]
    | some .synchronous, _ => [4]
    | some .expiry, _ => [5]
  manifest C := [UInt8.ofNat C.revision]
  storeBytes D := valueBytes (D .A 0) ++ valueBytes (D .A 1) ++ valueBytes (D .A 2) ++
    valueBytes (D .B 0) ++ valueBytes (D .B 1) ++ valueBytes (D .B 2)
  grantBytes t := grantBytes (t .A .zero) ++ grantBytes (t .A .two) ++
    grantBytes (t .B .zero) ++ grantBytes (t .B .two)

-- A fills its code part, B leaves four bytes of padding.
def program : Client → Program
  | .A => { code := [0x6f, 0, 0, 0, 0x13, 0, 0, 0], data := [7], entry := layout.start (.code .A) }
  | .B => { code := [0x6f, 0, 0, 0], data := [], entry := layout.start (.code .B) }

def policy : Policy where
  a0 := true
  a2 := true
  b0 := true
  store
    | .A, k => some (10 + k.val.toUInt32)
    | .B, _ => none
  data := initial program

def production : Candidate where
  revision := 1
  subjects := [0, 1, 2]
  routes := [(0, 2), (1, 2)]
  access r op p := K01.allowed r op p.object
  layout := layout
  phase := .A
  slots
    | .A | .B => 64
    | .serveA | .serveB => 25
  program := program
  store := policy.store
  grants := policy.table

def mismatched (case : Case) : Candidate :=
  { production with grants := case.change policy.table }

end Example

open Example in
theorem matched_checked : Checked profile production := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?grants⟩
  decide

#print axioms matched_checked

-- The mandatory control has to fail here, in the last step.
open Example in
theorem mismatched_checked : Checked profile (mismatched .six) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?grants⟩
  decide

end K11
