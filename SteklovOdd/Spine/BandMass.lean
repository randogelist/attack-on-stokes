import Spine.TrialExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A trace bound for the sum of two frequency bands. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The two trace constants add. No orthogonality on the restricted
boundary is required. -/
theorem band_mass_le_cost {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p u v : TrigPoly} (he : ∀ x, trigEval p x = trigEval u x + trigEval v x)
    {C D U V : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hu : bdryL2 Γ u ≤ C * U) (hv : bdryL2 Γ v ≤ D * V) :
    bdryL2 Γ p ≤ (C + D) * (U + V) := by
  have ct (r : ℝ) (q : TrigPoly) : Continuous (fun x => r * (trigEval q x) ^ 2) :=
    continuous_const.mul ((analyticOnNhd_trigEval q).continuous.pow 2)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f Γ volume :=
    hf.integrableOn_Icc.mono_set (hΓ.trans Set.Ico_subset_Icc_self)
  have hs : Continuous (fun x => (C + D) * D * (trigEval u x) ^ 2 +
      (C + D) * C * (trigEval v x) ^ 2) :=
    (ct ((C + D) * D) u).add (ct ((C + D) * C) v)
  have h : C * D * bdryL2 Γ p ≤
      (C + D) * D * bdryL2 Γ u + (C + D) * C * bdryL2 Γ v := by
    unfold bdryL2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi (ct ((C + D) * D) u)) (hi (ct ((C + D) * C) v))]
    refine integral_mono (hi (ct (C * D) p)) (hi hs) ?_
    intro x
    change C * D * (trigEval p x) ^ 2 ≤
      (C + D) * D * (trigEval u x) ^ 2 + (C + D) * C * (trigEval v x) ^ 2
    rw [he x]
    linarith only [sq_nonneg (D * trigEval u x - C * trigEval v x)]
  refine le_of_mul_le_mul_left ?_ (mul_pos hc hd)
  calc
    _ ≤ (C + D) * D * bdryL2 Γ u + (C + D) * C * bdryL2 Γ v := h
    _ ≤ (C + D) * D * (C * U) + (C + D) * C * (D * V) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (mul_pos (add_pos hc hd) hd).le)
        (mul_le_mul_of_nonneg_left hv (mul_pos (add_pos hc hd) hc).le)
    _ = _ := by ring

/-- Specialization to the native Fourier energies. -/
theorem band_mass_le {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {p u v : TrigPoly} (he : ∀ x, trigEval p x = trigEval u x + trigEval v x)
    {C D : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hu : bdryL2 Γ u ≤ C * dirichletEnergy u) (hv : bdryL2 Γ v ≤ D * dirichletEnergy v) :
    bdryL2 Γ p ≤ (C + D) * (dirichletEnergy u + dirichletEnergy v) :=
  band_mass_le_cost hΓ he hc hd hu hv

end SteklovOdd
