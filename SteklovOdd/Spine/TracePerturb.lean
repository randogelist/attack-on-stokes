import Spine.Separated
import Spine.ExcessSplit

/-! The quantitative first-harmonic gain also absorbs perturbations
with no support restriction. Their squared norm is the relevant cost. -/

namespace SteklovOdd

open Set

noncomputable def perturbScale (t : ℝ) : ℝ := (firstCoupling t)^2 / 6

def SmallPerturbation (t : ℝ) (v : ℕ → ℝ) (N : ℕ) : Prop :=
  (1 + 1 / perturbScale t) * halfNormSq (afterModes v 1) N ≤
    perturbScale t * halfCost v 1 +
      (cosineFraction t + 2 * perturbScale t) * halfCost (afterModes v 1) N

theorem perturbScale_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < perturbScale t :=
  div_pos (pow_pos (firstCoupling_pos ht) 2) (by norm_num)

theorem perturb_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) {N : ℕ}
    (hn : 1 ≤ N) (hs : SmallPerturbation t v N) :
    ∃ q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v N) t 0 q ≤ oddCosRecip t * halfCost v N := by
  let q := (v 0 * Real.cos (Real.pi*t/2))^2
  have hp := perturbScale_pos ht
  have h₀ : cosineFraction t + 2 * perturbScale t ≤ oddCosRecip t := by
    unfold perturbScale
    linarith only [cosineFraction_gain ht]
  have h₁ : (1 + perturbScale t) * cosineFraction t ≤ cosineFraction t + perturbScale t := by
    linarith only [mul_le_mul_of_nonneg_left (cosineFraction_bounds ht).2.le hp.le]
  have h := excessCost_add_le (continuous_halfSeries v 1)
    (continuous_halfSeries (afterModes v 1) N) t 0 q hp
  have hh : halfSeries v N = fun x => halfSeries v 1 x + halfSeries (afterModes v 1) N x :=
    funext (halfSeries_blocks v hn)
  have he : excessCost (halfSeries v 1) t 0 q = cosineFraction t * halfCost v 1 :=
    first_excess_exact v ht
  rw [← hh, he, halfSeries_sq] at h
  refine ⟨_, mul_nonneg (add_pos one_pos hp).le (sq_nonneg _), h.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (halfCost_nonneg v N))
  rw [halfCost_blocks v hn]
  unfold SmallPerturbation halfNormSq at hs
  linarith only [hs, mul_le_mul_of_nonneg_right h₁ (halfCost_nonneg v 1)]

end SteklovOdd
