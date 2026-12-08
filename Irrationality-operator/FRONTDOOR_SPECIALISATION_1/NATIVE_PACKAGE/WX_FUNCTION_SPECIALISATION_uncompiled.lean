import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE_uncompiled

/-!
WX07: specialize the denominator-cleared polynomial in z and the finitely
many prime responses at a rational point x > 1. This is an explicit
technical hypothesis until its polynomial proof is supplied.
-/
noncomputable section
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def WX_FUNCTION_SPECIALISATION : Prop :=
  ∀ (d : ℕ) (Q : QPoly (Option (Fin d))), Q ≠ 0 →
    ∃ (x : ℚ) (q : QPoly (Fin d)), 1 < x ∧ q ≠ 0 ∧
      ∀ y : Fin d → ℂ,
        evalQPoly Q (fun
          | none => (x : ℂ)
          | some i => y i) = evalQPoly q y

end NumberTheory.FrontdoorSpecialisation1
