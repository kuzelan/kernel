-- Checked after the unchanged K0.4 Image.lean and Main.lean.
namespace K07
open K04

def unpack (size : Nat) (words : List Nat) : File :=
  ⟨size, fun n => Fin.ofNat 256 (words.getD (n / 128) 0 / 256^(n % 128))⟩

-- INPUTS

def first := 0x80000000
def second := 0x87dfe000

def Allowed (b : Nat) : Prop := b % 4096 = 0 ∧ 0x80000000 ≤ b ∧ b + 8192 ≤ 0x87e00000

def layout (b : Nat) : Image :=
  ⟨b, [⟨5, 4096, b, 24, 24, 4096⟩, ⟨5, 8192, b + 4096, 12, 4096, 4096⟩]⟩

def bytes (word : Nat) : List Nat := (List.range 4).map fun i => word / 256^i % 256
def advance := bytes 0x00450513
def skip := bytes 0x00050513
def machine (step : List Nat) : List Nat :=
  bytes 0x30200073 ++ bytes 0x34102573 ++ step ++ bytes 0x34151073 ++ bytes 0x12300513 ++ bytes 0x30200073
def user : List Nat := bytes 0x02a00293 ++ bytes 0x00000073 ++ bytes 0x00000597
-- The word at T+4 as the linked file has it. It selects the case.
def word (f : File) : List Nat := (List.range 4).map fun d => (f.byte (4104 + d)).val

def expected (b : Nat) (step : List Nat) (a : Nat) : Option Cell :=
  if b ≤ a ∧ a < b + 24 then
    some ⟨(machine step).getD (a-b) 0, 5, some (4096 + (a-b))⟩
  else if b + 4096 ≤ a ∧ a < b + 4108 then
    some ⟨user.getD (a-(b+4096)) 0, 5, some (8192 + (a-(b+4096)))⟩
  else if b + 4108 ≤ a ∧ a < b + 8192 then
    some ⟨0, 5, none⟩
  else none

theorem bases : Allowed first ∧ Allowed second ∧ ∀ b, Allowed b → first ≤ b ∧ b ≤ second := by
  refine ⟨by unfold Allowed; decide +kernel, by unfold Allowed; decide +kernel, ?_⟩
  intro b h
  exact ⟨h.2.1, Nat.le_of_add_le_add_right (h.2.2 : b + 8192 ≤ second + 8192)⟩

-- The finite checks cover only file-backed bytes. Derive the entire
-- unbounded lookup, including fill and absence, without enumerating RAM.
def payload (f : File) (off n : Nat) (values : List Nat) : Bool :=
  (List.range n).all fun d => (f.byte (off + d)).val == values.getD d 0

theorem lookup_layout (b : Nat) (step : List Nat) (f : File)
    (shape : extract f = some (layout b))
    (m : payload f 4096 24 (machine step) = true) (u : payload f 8192 12 user = true)
    (a : Nat) : (extract f).bind (fun i => lookup f i a) = expected b step a := by
  have size : 8192 + 12 ≤ f.size := by
    have h := image_exact f (layout b) shape
    have count : 1 < K04.count f := by rw [← h.2.2.1]; exact Nat.lt_succ_self 1
    have bound := source_bound h.1 count
    rw [← Option.some.inj (h.2.2.2.1 1 count)] at bound
    exact bound
  simp only [payload, List.all_eq_true, List.mem_range, beq_iff_eq] at m u
  rw [shape, Option.bind_some]
  simp only [lookup, layout, List.find?_cons, List.find?_nil, contains]
  by_cases hm : b ≤ a ∧ a < b + 24
  · have d : a-b < 24 := by omega
    have p : 4096 + (a-b) < f.size := by omega
    simp [expected, hm, readCell, d, p, m _ d]
  by_cases hu : b + 4096 ≤ a ∧ a < b + 4096 + 4096
  · by_cases file : a < b + 4108
    · have d : a-(b+4096) < 12 := by omega
      have p : 8192 + (a-(b+4096)) < f.size := by omega
      simp [expected, hm, hu, file, readCell, d, p, u _ d]
    · have d : ¬ a-(b+4096) < 12 := by omega
      simp [expected, hm, hu, file, Nat.le_of_not_gt file, readCell, d]
  · have noFile : ¬ (b + 4096 ≤ a ∧ a < b + 4108) := fun h => hu ⟨h.1, by have := h.2; omega⟩
    have noFill : ¬ (b + 4108 ≤ a ∧ a < b + 8192) := fun h => hu ⟨by have := h.1; omega, by have := h.2; omega⟩
    simp [expected, hm, hu, noFile, noFill]

-- Both files hold the same bytes, each at its own base.
theorem linked_exact :
    ∃ step, (step = advance ∨ step = skip) ∧ word linked = step ∧ word high = step ∧
    Valid linked ∧ extract linked = some (layout first) ∧
    (∀ a, (extract linked).bind (fun i => lookup linked i a) = expected first step a) ∧
    Valid high ∧ extract high = some (layout second) ∧
    (∀ a, (extract high).bind (fun i => lookup high i a) = expected second step a) := by
  have s1 : extract linked = some (layout first) := by decide +kernel
  have s2 : extract high = some (layout second) := by decide +kernel
  exact ⟨word linked, by decide +kernel, rfl, by decide +kernel,
    (image_exact linked _ s1).1, s1, lookup_layout first _ linked s1 (by decide +kernel) (by decide +kernel),
    (image_exact high _ s2).1, s2, lookup_layout second _ high s2 (by decide +kernel) (by decide +kernel)⟩

#print axioms bases
#print axioms lookup_layout
#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
def transcription (f : File) := toString ((List.range f.size).map fun p => (f.byte p).val)
def probe (f : File) (b : Nat) := report f ((List.range 8194).map (b-1 + ·))
#eval IO.println ("transcription linked " ++ transcription linked)
#eval IO.println ("transcription high " ++ transcription high)
#eval IO.println ("probe linked " ++ probe linked first)
#eval IO.println ("probe high " ++ probe high second)

end K07
