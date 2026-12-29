import SCBConservation.Spine.Deduction

/-!
Extract a finite list of nonlogical axioms from any Hilbert proof.
This only concerns proofs that exist. The list includes the actual
scheme instances used by the derivation.
-/
set_option autoImplicit false
namespace SCBConservation.Unconditional

def fragment (l : List F) : Theory := fun a => a ∈ l

theorem finite_support {T : Theory} {p : F} (h : Proves T p) :
    ∃ l : List F, (∀ a ∈ l, T a) ∧ Proves (fragment l) p := by
  induction h with
  | @base p hp =>
    refine ⟨[p], ?_, .base (List.mem_cons.mpr (Or.inl rfl))⟩
    intro a ha
    have he : a = p := by simpa using ha
    exact he.symm ▸ hp
  | k p q => exact ⟨[], by simp, .k p q⟩
  | s p q r => exact ⟨[], by simp, .s p q r⟩
  | classicalDN p => exact ⟨[], by simp, .classicalDN p⟩
  | dist x p q => exact ⟨[], by simp, .dist x p q⟩
  | constAll x p hf => exact ⟨[], by simp, .constAll x p hf⟩
  | spec x y p hs => exact ⟨[], by simp, .spec x y p hs⟩
  | eqRefl x => exact ⟨[], by simp, .eqRefl x⟩
  | replaceEq x y p hs => exact ⟨[], by simp, .replaceEq x y p hs⟩
  | mp _ _ ih ih' =>
    obtain ⟨l, hl, h₁⟩ := ih
    obtain ⟨r, hr, h₂⟩ := ih'
    refine ⟨l ++ r, ?_, .mp (h₁.weaken (U := fragment (l ++ r)) ?_)
      (h₂.weaken (U := fragment (l ++ r)) ?_)⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (hl a) (hr a)
    · exact fun _ ha => List.mem_append.mpr (Or.inl ha)
    · exact fun _ ha => List.mem_append.mpr (Or.inr ha)
  | gen i _ ih =>
    obtain ⟨l, hl, h₁⟩ := ih
    exact ⟨l, hl, .gen i h₁⟩

end SCBConservation.Unconditional
