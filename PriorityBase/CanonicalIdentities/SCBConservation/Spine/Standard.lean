import SCBConservation.Spine.Arithmetic

/-!
Standard interpretation by Ackermann codes of hereditarily finite sets.
The numerical proof here concerns the ordinary finite structure only.
It is never used to infer truth in all models of ZFC.
-/
set_option autoImplicit false
namespace SCBConservation.Standard

/-- In the Ackermann presentation, x ∈ y means bit x of y is set. -/
def hf : World where
  carrier := ℕ
  point := 0
  rel x y := Nat.testBit y x = true

def blank : Env hf := fun _ => hf.point
def row (b k c : ℕ) : Env hf :=
  Function.update (Function.update (Function.update blank 0 b) 1 k) 2 c

/-- Incoming b and k are zero-based. The actual experiment uses b+1 and k+1. -/
def verifies (D : Test) (b k c : ℕ) : Prop := eval hf D.check (row b k c)
def Uniform (D : Test) : Prop := ∃ b : ℕ, ∀ k : ℕ, ∃ c : ℕ, verifies D b k c

theorem budget_iff (D : Test) : Holds hf D.body ↔ Uniform D := by
  constructor
  · intro h
    have h₀ := h blank
    unfold Test.body at h₀
    obtain ⟨b, hb⟩ := (eval_ex _ _ _ _).mp h₀
    refine ⟨b, ?_⟩
    intro k
    obtain ⟨c, hc⟩ := (eval_ex _ _ _ _).mp (hb k)
    exact ⟨c, hc⟩
  · rintro ⟨b, h⟩
    apply holds_of_closed D.closed blank
    unfold Test.body
    apply (eval_ex _ _ _ _).mpr
    refine ⟨b, ?_⟩
    intro k
    obtain ⟨c, hc⟩ := h k
    exact (eval_ex _ _ _ _).mpr ⟨c, hc⟩

end SCBConservation.Standard
