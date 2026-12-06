import LanglandsAssembly.AHVRPNTOnlyGRHCore

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTStandardCompletionBridge

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open PoissonLelong

private theorem gammaFactor_ne_zero_of_re_pos
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

private theorem primitive_one_level
    {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (h1 : χ = 1) :
    q = 1 := by
  subst χ
  have hc := (DirichletCharacter.isPrimitive_def _).mp hχ
  rw [DirichletCharacter.conductor_one] at hc
  exact hc.symm

/--
The copied entire-xi normalization vanishes at every nontrivial zeta zero.
This is purely algebraic from Mathlib's completed-zeta identity.
-/
theorem entireRiemannXi_eq_zero_of_riemannZeta_eq_zero
    {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) :
    entireRiemannXi s = 0 := by
  have h0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs0
  have h1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  have hGamma : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hCompleted : completedRiemannZeta s = 0 := by
    have hdef := riemannZeta_def_of_ne_zero h0
    rw [hdef] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hGamma
  have hrel := completedRiemannZeta_eq s
  rw [hCompleted] at hrel
  have hZ0 :
      completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by
    calc
      completedRiemannZeta₀ s =
          (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) +
            1 / s + 1 / (1 - s) := by ring
      _ = 0 + 1 / s + 1 / (1 - s) := by rw [← hrel]
      _ = 1 / s + 1 / (1 - s) := by ring
  have h1s : 1 - s ≠ 0 := by
    intro h
    exact h1 (Eq.symm (sub_eq_zero.mp h))
  unfold entireRiemannXi
  rw [hZ0]
  field_simp [h0, h1s] <;> ring

/-- Functional equation of the copied principal entire-xi normalization. -/
theorem entireRiemannXi_one_sub (s : ℂ) :
    entireRiemannXi (1 - s) = entireRiemannXi s := by
  unfold entireRiemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- The copied principal entire-xi normalization is nonzero at the Euler anchor 2. -/
theorem entireRiemannXi_two_ne_zero :
    entireRiemannXi 2 ≠ 0 := by
  have hzeta : riemannZeta (2 : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hCompleted : completedRiemannZeta (2 : ℂ) ≠ 0 := by
    intro hc
    apply hzeta
    rw [riemannZeta_def_of_ne_zero (by norm_num), hc, zero_div]
  have heq :
      entireRiemannXi 2 = completedRiemannZeta 2 := by
    unfold entireRiemannXi
    rw [completedRiemannZeta_eq]
    norm_num <;> ring
  rw [heq]
  exact hCompleted

/-- Nonprincipal functional equation after the conductor normalization copied by the sharp endpoint. -/
theorem completion_one_sub_nonprincipal
    {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) :
    completion χ (1 - s) =
      χ.rootNumber * completion χ⁻¹ s := by
  classical
  have hinv : χ⁻¹ ≠ 1 := fun h => hne (inv_eq_one.mp h)
  have hpow :
      (q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2) =
        (q : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (NeZero.ne (q : ℂ))]
    congr 1 <;> ring
  simp only [completion, if_neg hne, if_neg hinv,
    hχ.completedLFunction_one_sub]
  calc
    (q : ℂ) ^ ((1 - s) / 2) *
          ((q : ℂ) ^ (s - 1 / 2) * χ.rootNumber *
            DirichletCharacter.completedLFunction χ⁻¹ s) =
        ((q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2)) *
          (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = χ.rootNumber *
          ((q : ℂ) ^ (s / 2) *
            DirichletCharacter.completedLFunction χ⁻¹ s) := by
      rw [hpow]
      ring

/-- Every primitive open-strip L-zero is a zero of the copied entire completion. -/
theorem completion_eq_zero_of_LFunction_eq_zero
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    completion χ s = 0 := by
  classical
  by_cases h1 : χ = 1
  · have hq := primitive_one_level hχ h1
    subst q
    subst χ
    simp only [DirichletCharacter.LFunction_modOne_eq] at hz
    simp only [completion, if_pos rfl]
    exact entireRiemannXi_eq_zero_of_riemannZeta_eq_zero hs0 hs1 hz
  · have hsne : s ≠ 0 := by
      intro h
      subst s
      norm_num at hs0
    have hGamma := gammaFactor_ne_zero_of_re_pos χ hs0
    have hdef :=
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        χ s (.inl hsne)
    rw [hdef] at hz
    have hc :
        DirichletCharacter.completedLFunction χ s = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right hGamma
    simp [completion, h1, hc]

/-- Reflection of zeros for the copied primitive completion. -/
theorem completion_reflected_zero
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    {s : ℂ} (hz : completion χ s = 0) :
    completion χ⁻¹ (1 - s) = 0 := by
  classical
  by_cases h1 : χ = 1
  · have hq := primitive_one_level hχ h1
    subst q
    subst χ
    simp only [inv_one, completion, if_pos rfl] at hz ⊢
    rw [entireRiemannXi_one_sub]
    exact hz
  · have hinv : χ⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
    have hInv : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact (DirichletCharacter.isPrimitive_def χ).mp hχ
    have hfe :=
      completion_one_sub_nonprincipal
        (χ := χ⁻¹) hInv hinv s
    rw [hfe, inv_inv, hz, mul_zero]

/-- Unconditional nonzero Euler anchor for the copied completion. -/
theorem completion_two_ne_zero
    {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    completion χ 2 ≠ 0 := by
  classical
  by_cases h1 : χ = 1
  · simp only [completion, if_pos h1]
    exact entireRiemannXi_two_ne_zero
  · simp only [completion, if_neg h1]
    apply mul_ne_zero
    · exact Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (q : ℂ)))
    · intro hc
      have hL :
          DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re
          χ (.inl h1) (by norm_num)
      apply hL
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        χ 2 (.inl (by norm_num)), hc, zero_div]

/-- Standard, non-project-axiomatic primitive completion bridge. -/
def standardPrimitiveCompletionBridge :
    PrimitiveCompletionBridge where
  zero_readout := by
    intro q _ χ hχ s hs0 hs1 hz
    exact completion_eq_zero_of_LFunction_eq_zero χ hχ hs0 hs1 hz
  reflected_zero := by
    intro q _ χ hχ s hz
    exact completion_reflected_zero χ hχ hz

/-- Standard anchor family used by the reduced GRH analytic closure. -/
theorem standardAnchor :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → completion χ 2 ≠ 0 := by
  intro q _ χ _
  exact completion_two_ne_zero χ

#print axioms entireRiemannXi_eq_zero_of_riemannZeta_eq_zero
#print axioms entireRiemannXi_one_sub
#print axioms entireRiemannXi_two_ne_zero
#print axioms completion_one_sub_nonprincipal
#print axioms completion_eq_zero_of_LFunction_eq_zero
#print axioms completion_reflected_zero
#print axioms completion_two_ne_zero
#print axioms standardPrimitiveCompletionBridge
#print axioms standardAnchor

end AHVRPNTStandardCompletionBridge
end LanglandsAssembly
