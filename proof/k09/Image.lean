-- Checked after the unchanged K0.4 Image.lean and Main.lean and the shared Pages.lean.
namespace K09
open K04 Pages

-- INPUTS

def deny := bytes 0x01c00313
def allow := bytes 0x01d00313
def machine (rights : List Nat) : List Nat :=
  bytes 0x00001297 ++ bytes 0x0022d293 ++ bytes 0x1ff28293 ++ bytes 0x3b029073 ++ rights ++
  bytes 0x3a031073 ++ bytes 0x3b0023f3 ++ bytes 0x3a002e73 ++ bytes 0x30200073
def user : List Nat := bytes 0x00000297 ++ bytes 0x0082a503 ++ bytes 0x600dda7a
-- The word at b+16 as the linked file has it. It selects the case.
def word (f : File) : List Nat := (List.range 4).map fun d => (f.byte (4112 + d)).val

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

#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
#eval IO.println ("transcription linked " ++ transcription linked)
#eval IO.println ("transcription high " ++ transcription high)
#eval IO.println ("probe linked " ++ probe linked first)
#eval IO.println ("probe high " ++ probe high second)

end K09
