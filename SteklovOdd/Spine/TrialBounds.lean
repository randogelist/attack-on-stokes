import Spine.MinMax
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-! Scale invariance and bounds for the exact trigonometric trial tuples. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem energy_nonneg (p : TrigPoly) : 0 ≤ dirichletEnergy p := by
  unfold dirichletEnergy Finsupp.sum
  refine mul_nonneg Real.pi_pos.le (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg (n + 1)) (sq_nonneg _)

theorem mass_nonneg (Γ : Set ℝ) (p : TrigPoly) : 0 ≤ bdryL2 Γ p := by
  unfold bdryL2
  exact integral_nonneg fun _ => sq_nonneg _

/-- This positive-support test is sufficient even for a merely measurable set. -/
theorem mass_pos_iff_support (Γ : Set ℝ) (p : TrigPoly)
    (hi : IntegrableOn (fun θ => (trigEval p θ) ^ 2) Γ volume) :
    0 < bdryL2 Γ p ↔ 0 < volume (Function.support (fun θ => (trigEval p θ) ^ 2) ∩ Γ) := by
  unfold bdryL2
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun θ => sq_nonneg (trigEval p θ)) hi

theorem trigEval_scale (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    trigEval (a • p) θ = a * trigEval p θ := by
  have h₁ : (a • p).1 = a • p.1 := rfl
  have h₂ : (a • p).2 = a • p.2 := rfl
  simp only [trigEval, h₁, h₂, Finsupp.sum, Finsupp.support_smul_eq ha,
    Finsupp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

theorem mass_scale (Γ : Set ℝ) (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) :
    bdryL2 Γ (a • p) = a ^ 2 * bdryL2 Γ p := by
  unfold bdryL2
  simp only [trigEval_scale p ha, mul_pow]
  exact integral_const_mul _ _

private theorem scale_weighted (p : ℕ →₀ ℝ) (w : ℕ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    (a • p).sum (fun n x => w n * x ^ 2) = a ^ 2 * p.sum (fun n x => w n * x ^ 2) := by
  simp only [Finsupp.sum, Finsupp.support_smul_eq ha, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_pow]
  refine Finset.sum_congr rfl ?_
  intro n _
  exact mul_left_comm _ _ _

theorem energy_scale (p : TrigPoly) {a : ℝ} (ha : a ≠ 0) :
    dirichletEnergy (a • p) = a ^ 2 * dirichletEnergy p := by
  have h₁ : (a • p).1 = a • p.1 := rfl
  have h₂ : (a • p).2 = a • p.2 := rfl
  unfold dirichletEnergy
  rw [h₁, h₂, scale_weighted p.1 (fun n => (n : ℝ)) ha,
    scale_weighted p.2 (fun n => ((n + 1 : ℕ) : ℝ)) ha, ← mul_add, mul_left_comm]

variable {k : ℕ} {Γ : Set ℝ}

theorem trialQuot_scale (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly)
    (c : Fin (k + 1) → ℝ) {a : ℝ} (ha : a ≠ 0) :
    trialQuot Γ u (a • c) = trialQuot Γ u c := by
  have he : (∑ j, (a • c) j • u j) = a • ∑ j, c j • u j := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
  unfold trialQuot
  rw [he, energy_scale _ ha, mass_scale Γ _ ha, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-- The nonzero coefficient family can be normalized to the compact unit sphere. -/
theorem trialValues_bdd_of_continuous (u : Fin (k + 1) → TrigPoly)
    (hc : ContinuousOn (trialQuot Γ u) (Metric.sphere 0 1)) :
    BddAbove (trialValues Γ u) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).bddAbove_image hc
  refine ⟨M, ?_⟩
  rintro r ⟨c, hne, rfl⟩
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hne
  have hs : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin (k + 1) → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  exact hM ⟨_, hs, trialQuot_scale Γ u c (inv_pos.mpr hp).ne'⟩

theorem rayleighMax_nonneg (Γ : Set ℝ) (u : Fin (k + 1) → TrigPoly) :
    0 ≤ rayleighMax k Γ u := by
  change 0 ≤ sSup (trialValues Γ u)
  apply Real.sSup_nonneg
  rintro r ⟨c, _, rfl⟩
  exact div_nonneg (energy_nonneg _) (mass_nonneg Γ _)

theorem trialMaxima_bddBelow (k : ℕ) (Γ : Set ℝ) : BddBelow (trialMaxima k Γ) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, rfl⟩
  exact rayleighMax_nonneg Γ u

theorem steklovEig_nonneg (k : ℕ) (Γ : Set ℝ) : 0 ≤ steklovEig k Γ := by
  change 0 ≤ sInf (trialMaxima k Γ)
  apply Real.sInf_nonneg
  rintro r ⟨u, _, rfl⟩
  exact rayleighMax_nonneg Γ u

/-- BX07 now requires only the approximating tuples. -/
theorem steklovEig_upper_of_trials {L : ℝ}
    (hw : ∀ ε : ℝ, 0 < ε → ∃ u : Fin (k + 1) → TrigPoly, TrialInjective Γ u ∧
      ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → trialQuot Γ u c ≤ L + ε) :
    steklovEig k Γ ≤ L :=
  steklovEig_upper (trialMaxima_bddBelow k Γ) hw

end SteklovOdd
