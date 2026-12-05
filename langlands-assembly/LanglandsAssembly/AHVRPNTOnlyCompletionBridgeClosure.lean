import LanglandsAssembly.AHVRPNTOnlyGRHCore
import LanglandsAssembly.AHVRPNTOnlyAxiomAssembly
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyCompletionBridgeClosure

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open PoissonLelong

/-!
# Unconditional completion bridge and anchor closure

This module removes the two non-analytic completion obligations from the
AHVRPNT-only primitive-GRH core.

* `completion χ 2 ≠ 0` is proved unconditionally in the Euler-product
  half-plane.
* Primitive L-function strip zeros map to zeros of the copied completion.
* Completion zeros reflect under `s ↦ 1-s` and character inversion.

No RH, GRH, PLSI, HVR, AHVR resolvent, or Ramanujan proposition is assumed.
After these closures the remaining AHVRPNT-only GRH frontier consists of four
analytic construction targets: local duality, moving Abel control, fixed-tail
control, and the harmonic/holomorphic lift.
-/

/-- Away from 0 and 1, the copied principal entire function is the usual
completed zeta multiplied by the standard polynomial factor. -/
theorem entireRiemannXi_eq_completedRiemannZeta
    {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    entireRiemannXi s =
      (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  have h10 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [completedRiemannZeta_eq]
  field_simp [h0, h10]
  <;> ring

/-- The anchor in the principal branch is nonzero without RH. -/
theorem entireRiemannXi_two_ne_zero :
    entireRiemannXi 2 ≠ 0 := by
  rw [entireRiemannXi_eq_completedRiemannZeta
    (by norm_num : (2 : ℂ) ≠ 0)
    (by norm_num : (2 : ℂ) ≠ 1)]
  norm_num
  intro hz
  have hzeta : riemannZeta (2 : ℂ) = 0 := by
    rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), hz, zero_div]
  exact (riemannZeta_ne_zero_of_one_le_re
    (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)) hzeta

/-- Nonprincipal completed Dirichlet L-functions are nonzero at s=2 by the
ordinary Euler-product nonvanishing theorem. -/
theorem completedLFunction_two_ne_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DirichletCharacter.completedLFunction χ 2 ≠ 0 := by
  intro hz
  have hL : DirichletCharacter.LFunction χ 2 = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      χ 2 (.inl (by norm_num : (2 : ℂ) ≠ 0))]
    rw [hz, zero_div]
  exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re
    χ (by right; norm_num) (by norm_num)) hL

/-- The copied completion is nonzero at the fixed anchor s=2 for every
character, independently of GRH. -/
theorem completion_two_ne_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    completion χ 2 ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simp only [completion, if_pos hχ]
    exact entireRiemannXi_two_ne_zero
  · simp only [completion, if_neg hχ]
    exact mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (q : ℂ))))
      (completedLFunction_two_ne_zero χ)

/-- Principal symmetry is inherited directly from the functional equation of
the pole-subtracted completed zeta. -/
theorem entireRiemannXi_one_sub (s : ℂ) :
    entireRiemannXi (1 - s) = entireRiemannXi s := by
  unfold entireRiemannXi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- Nonprincipal functional equation after conductor normalization. -/
theorem completion_one_sub_nonprincipal
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (s : ℂ) :
    completion χ (1 - s) = χ.rootNumber * completion χ⁻¹ s := by
  classical
  have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hpow : (q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2) =
      (q : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (NeZero.ne (q : ℂ))]
    congr 1 <;> ring
  simp only [completion, if_neg hχ, if_neg hinv, hprim.completedLFunction_one_sub]
  calc
    _ = ((q : ℂ) ^ ((1 - s) / 2) * (q : ℂ) ^ (s - 1 / 2)) *
        (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = _ := by rw [hpow]; ring

/-- Strip zeros of a primitive Dirichlet L-function are zeros of the copied
completion. This is a normalization theorem, not GRH. -/
theorem completion_eq_zero_of_LFunction_eq_zero
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}
    (hprim : χ.IsPrimitive)
    (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    completion χ s = 0 := by
  classical
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs0
  have h1 : s ≠ 1 := by
    rintro rfl
    norm_num at hs1
  by_cases hχ : χ = 1
  · subst χ
    have hq : q = 1 := by
      have hp := (DirichletCharacter.isPrimitive_def _).mp hprim
      rwa [DirichletCharacter.conductor_one, eq_comm] at hp
    subst q
    have hGamma : Complex.Gammaℝ s ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hzeta : riemannZeta s = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    have hCompleted : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero h0] at hzeta
      exact (div_eq_zero_iff.mp hzeta).resolve_right hGamma
    simp only [completion, if_pos rfl]
    rw [entireRiemannXi_eq_completedRiemannZeta h0 h1, hCompleted, mul_zero]
  · have hGamma : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
      · rw [ho.gammaFactor_def]
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.one_re]
        linarith
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      χ s (.inl h0)] at hz
    have hCompleted :
        DirichletCharacter.completedLFunction χ s = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right hGamma
    simp only [completion, if_neg hχ, hCompleted, mul_zero]

/-- Completion zeros reflect under the primitive functional equation. -/
theorem completion_reflected_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (ρ : ℂ)
    (hz : completion χ ρ = 0) :
    completion χ⁻¹ (1 - ρ) = 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp only [inv_one, completion, if_pos rfl] at hz ⊢
    rw [entireRiemannXi_one_sub]
    exact hz
  · have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hprimInv : (χ⁻¹).IsPrimitive := primitive_inv hprim
    have hfe :=
      completion_one_sub_nonprincipal
        (χ := χ⁻¹) hprimInv hinv ρ
    simpa [hz] using hfe

/-- The standard primitive completion bridge is theorem-constructed. -/
def primitiveCompletionBridge : PrimitiveCompletionBridge where
  zero_readout := by
    intro q _ χ hχ ρ h0 h1 hz
    exact completion_eq_zero_of_LFunction_eq_zero hχ h0 h1 hz
  reflected_zero := by
    intro q _ χ hχ ρ hz
    exact completion_reflected_zero χ hχ ρ hz

/-- The remaining analytic closure after eliminating the unconditional anchor. -/
structure ReducedGRHAnalyticClosure where
  duality :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive →
      ∀ T : ℝ, 0 < T → LocalDualityProvider χ T
  movingAbel :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → MovingAbelControl χ
  fixedTail :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → FixedAbscissaTailControl χ
  harmonicLift :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → HarmonicAnalyticLift χ

/-- Fill the old anchor field with the unconditional theorem. -/
def ReducedGRHAnalyticClosure.toGRHAnalyticClosure
    (A : ReducedGRHAnalyticClosure) :
    GRHAnalyticClosure where
  duality := A.duality
  movingAbel := A.movingAbel
  fixedTail := A.fixedTail
  harmonicLift := A.harmonicLift
  anchor := by
    intro q _ χ hχ
    exact completion_two_ne_zero χ

/-- AHVRPNT implies primitive Dirichlet GRH once only the four genuinely
analytic targets are constructed. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_FOUR_ANALYTIC_TARGETS
    (A : ReducedGRHAnalyticClosure) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_CORE
    A.toGRHAnalyticClosure primitiveCompletionBridge

/-- Exact four-target proposition for independent proof development. -/
def FourAnalyticTargets : Prop :=
  AHVRPNTOnlyAxiomAssembly.LocalDualityTarget ∧
  AHVRPNTOnlyAxiomAssembly.MovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.FixedTailTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

/-- The four target propositions build the reduced closure record. -/
def reducedClosureOfFourTargets
    (h : FourAnalyticTargets) :
    ReducedGRHAnalyticClosure where
  duality := h.1
  movingAbel := h.2.1
  fixedTail := h.2.2.1
  harmonicLift := h.2.2.2

/-- Four analytic targets now suffice for primitive Dirichlet GRH from the sole
AHVRPNT arithmetic root. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_TARGETS
    (h : FourAnalyticTargets) :
    PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_FOUR_ANALYTIC_TARGETS
    (reducedClosureOfFourTargets h)

end AHVRPNTOnlyCompletionBridgeClosure
end LanglandsAssembly
