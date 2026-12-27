-- Checked after the unchanged K0.4 Image.lean and Main.lean.
namespace K09
open K04

def unpack (size : Nat) (words : List Nat) : File :=
  ⟨size, fun n => Fin.ofNat 256 (words.getD (n / 128) 0 / 256^(n % 128))⟩

-- INPUTS

def first := 0x80000000
def second := 0x87dfe000

def Allowed (b : Nat) : Prop := b % 4096 = 0 ∧ 0x80000000 ≤ b ∧ b + 8192 ≤ 0x87e00000

-- One Machine page and one User page, given their file-backed bytes.
def layout (b : Nat) (machine user : List Nat) : Image :=
  ⟨b, [⟨5, 4096, b, machine.length, machine.length, 4096⟩, ⟨5, 8192, b + 4096, user.length, 4096, 4096⟩]⟩

def expected (b : Nat) (machine user : List Nat) (a : Nat) : Option Cell :=
  if b ≤ a ∧ a < b + machine.length then
    some ⟨machine.getD (a-b) 0, 5, some (4096 + (a-b))⟩
  else if b + 4096 ≤ a ∧ a < b + 4096 + user.length then
    some ⟨user.getD (a-(b+4096)) 0, 5, some (8192 + (a-(b+4096)))⟩
  else if b + 4096 + user.length ≤ a ∧ a < b + 8192 then
    some ⟨0, 5, none⟩
  else none

def bytes (word : Nat) : List Nat := (List.range 4).map fun i => word / 256^i % 256
def deny := bytes 0x01c00313
def allow := bytes 0x01d00313
def machine (rights : List Nat) : List Nat :=
  bytes 0x00001297 ++ bytes 0x0022d293 ++ bytes 0x1ff28293 ++ bytes 0x3b029073 ++ rights ++
  bytes 0x3a031073 ++ bytes 0x3b0023f3 ++ bytes 0x3a002e73 ++ bytes 0x30200073
def user : List Nat := bytes 0x00000297 ++ bytes 0x0082a503 ++ bytes 0x600dda7a
-- The word at b+16 as the linked file has it. It selects the case.
def word (f : File) : List Nat := (List.range 4).map fun d => (f.byte (4112 + d)).val

theorem bases : Allowed first ∧ Allowed second ∧ ∀ b, Allowed b → first ≤ b ∧ b ≤ second := by
  refine ⟨by unfold Allowed; decide +kernel, by unfold Allowed; decide +kernel, ?_⟩
  intro b h
  exact ⟨h.2.1, Nat.le_of_add_le_add_right (h.2.2 : b + 8192 ≤ second + 8192)⟩

-- The finite checks cover only file-backed bytes. Derive the entire
-- unbounded lookup, including fill and absence, without enumerating RAM.
def payload (f : File) (off : Nat) (values : List Nat) : Bool :=
  (List.range values.length).all fun d => (f.byte (off + d)).val == values.getD d 0

theorem lookup_layout (b : Nat) (m u : List Nat) (f : File)
    (fits : m.length ≤ 4096 ∧ 0 < u.length ∧ u.length ≤ 4096) (shape : extract f = some (layout b m u))
    (hm : payload f 4096 m = true) (hu : payload f 8192 u = true) (a : Nat) :
    (extract f).bind (fun i => lookup f i a) = expected b m u a := by
  have size : 8192 + u.length ≤ f.size := by
    have h := image_exact f (layout b m u) shape
    have count : 1 < K04.count f := by rw [← h.2.2.1]; exact Nat.lt_succ_self 1
    have bound := source_bound h.1 count
    rw [← Option.some.inj (h.2.2.2.1 1 count)] at bound
    exact bound
  simp only [payload, List.all_eq_true, List.mem_range, beq_iff_eq] at hm hu
  rw [shape, Option.bind_some]
  simp only [lookup, layout, List.find?_cons, List.find?_nil, contains]
  by_cases code : b ≤ a ∧ a < b + m.length
  · have d : a-b < m.length := by omega
    have p : 4096 + (a-b) < f.size := by omega
    simp [expected, code, readCell, d, p, hm _ d]
  by_cases page : b + 4096 ≤ a ∧ a < b + 4096 + 4096
  · by_cases file : a < b + 4096 + u.length
    · have d : a-(b+4096) < u.length := by omega
      have p : 8192 + (a-(b+4096)) < f.size := by omega
      simp [expected, code, page, file, readCell, d, p, hu _ d]
    · have d : ¬ a-(b+4096) < u.length := by omega
      simp [expected, code, page, file, Nat.le_of_not_gt file, readCell, d]
  · have noFile : ¬ (b + 4096 ≤ a ∧ a < b + 4096 + u.length) := fun h => page ⟨h.1, by have := h.2; omega⟩
    have noFill : ¬ (b + 4096 + u.length ≤ a ∧ a < b + 8192) := fun h => page ⟨by have := h.1; omega, by have := h.2; omega⟩
    simp [expected, code, page, noFile, noFill]

-- Both files hold the same bytes, each at its own base.
theorem linked_exact :
    ∃ rights, (rights = deny ∨ rights = allow) ∧ word linked = rights ∧ word high = rights ∧
    Valid linked ∧ extract linked = some (layout first (machine rights) user) ∧
    (∀ a, (extract linked).bind (fun i => lookup linked i a) = expected first (machine rights) user a) ∧
    Valid high ∧ extract high = some (layout second (machine rights) user) ∧
    (∀ a, (extract high).bind (fun i => lookup high i a) = expected second (machine rights) user a) := by
  have s1 : extract linked = some (layout first (machine (word linked)) user) := by decide +kernel
  have s2 : extract high = some (layout second (machine (word linked)) user) := by decide +kernel
  have fits : (machine (word linked)).length ≤ 4096 ∧ 0 < user.length ∧ user.length ≤ 4096 := by decide +kernel
  exact ⟨word linked, by decide +kernel, rfl, by decide +kernel,
    (image_exact linked _ s1).1, s1, lookup_layout first _ _ linked fits s1 (by decide +kernel) (by decide +kernel),
    (image_exact high _ s2).1, s2, lookup_layout second _ _ high fits s2 (by decide +kernel) (by decide +kernel)⟩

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

end K09
