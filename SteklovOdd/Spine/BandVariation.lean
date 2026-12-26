import Spine.ProfileOrder
import Spine.SymVolume
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Uniform control of mass variation for a finite band of odd cosines. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- Cauchy-Schwarz uses at most N active frequencies. -/
theorem band_pointwise_mass {N : ℕ} {a : ℕ →₀ ℝ} (haN : a.support ⊆ Finset.range N)
    (x : ℝ) :
    (trigEval (baseMode 1 a) x) ^ 2 ≤
      (N : ℝ) * ∑ i ∈ a.support, (a i) ^ 2 := by
  let g (i : ℕ) := Real.cos ((modeFreq 1 i : ℝ) * x)
  have hg : (∑ i ∈ a.support, (g i) ^ 2) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ a.support, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold g
        have hcos (y : ℝ) : Real.cos y ^ 2 ≤ 1 := by
          linarith only [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.sin y)]
        exact hcos _
      _ = (a.support.card : ℝ) := by simp
      _ ≤ (N : ℝ) := Nat.cast_le.mpr (by simpa using Finset.card_le_card haN)
  rw [eval_baseMode, mul_comm (N : ℝ)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq a.support (fun i => a i) g).trans
    (mul_le_mul_of_nonneg_left hg (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The frequency-weighted sum on the right is the energy divided by π. -/
theorem band_pointwise {N : ℕ} {a : ℕ →₀ ℝ} (haN : a.support ⊆ Finset.range N)
    (x : ℝ) :
    (trigEval (baseMode 1 a) x) ^ 2 ≤
      (N : ℝ) * ∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2 := by
  have he : (∑ i ∈ a.support, (a i) ^ 2) ≤
      ∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (le_modeFreq 1 i))
  exact (band_pointwise_mass haN x).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N))

/-- Integrating the nonnegative deficit from the uniform bound on nested
arcs gives a Lipschitz bound relative to the energy of the band. -/
theorem band_mass_variation {α β : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hb : β ∈ Set.Ioo (0 : ℝ) 1) (hab : α ≤ β) {N : ℕ} {a : ℕ →₀ ℝ}
    (haN : a.support ⊆ Finset.range N) :
    bdryL2 (symArcs β 2) (baseMode 1 a) ≤ bdryL2 (symArcs α 2) (baseMode 1 a) +
      (2 * (N : ℝ) * (β - α)) * dirichletEnergy (baseMode 1 a) := by
  let C := (N : ℝ) * ∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2
  let f (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  let D (x : ℝ) := C - f x
  have hn (x : ℝ) : 0 ≤ D x := sub_nonneg.mpr (band_pointwise haN x)
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hC : Continuous (fun _ : ℝ => C) := continuous_const
  have hi {u : ℝ → ℝ} (hu : Continuous u) (t : ℝ) : IntegrableOn u (symArcs t 2) volume := by
    have h : IntegrableOn u (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
      hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    exact h.mono_set (fun _ hx => hx.1)
  have hd {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ x in symArcs t 2, D x) =
        2 * Real.pi * t * C - bdryL2 (symArcs t 2) (baseMode 1 a) := by
    change (∫ x in symArcs t 2, C - f x) = 2 * Real.pi * t * C - ∫ x in symArcs t 2, f x
    rw [integral_sub (hi hC t) (hi hc t), setIntegral_const, smul_eq_mul, Measure.real,
      volume_symArcs ht (Nat.succ_pos 1), ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ht.1).le]
  have h : (∫ x in symArcs α 2, D x) ≤ ∫ x in symArcs β 2, D x :=
    setIntegral_mono_set (hi (hC.sub hc) β) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => symArcs_nested hab 2 hx)
  rw [hd ha, hd hb] at h
  unfold C at h
  rw [energy_baseMode_formula Nat.one_pos]
  linarith only [h]

end SteklovOdd
