import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Domination on the even samples

The inverse of the perturbed right-hand factor is allowed to grow like 4^m.
Only the growth hypothesis for the positive branch carries this weight.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

private theorem sample_norm_bound {f : ℕ → ℂ} {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ᶠ m in atTop, ‖f m‖ ≤ g m) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hg.eventually (gt_mem_nhds hε)] with m hm hn
  rw [dist_eq_norm, sub_zero]
  exact lt_of_le_of_lt hm hn

/-- Drop the weight when no reciprocal estimate is required. -/
theorem sample_unweighted {a : ℕ → ℂ}
    (hdom : ∀ Q : Polynomial ℂ,
      Tendsto (fun m : ℕ => ‖Q.eval (2 * (m : ℂ)) / a m‖ * (4 : ℝ)^m) atTop (𝓝 0))
    (Q : Polynomial ℂ) :
    Tendsto (fun m : ℕ => Q.eval (2 * (m : ℂ)) / a m) atTop (𝓝 0) := by
  apply sample_norm_bound (hdom Q)
  exact Eventually.of_forall fun m =>
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

/-- The factor on the right is eventually nonzero, and the quotient of
the two sides tends to zero. The lower bound on P suffices on its own. -/
theorem sample_domination (U V P : Polynomial ℂ) (a b c : ℕ → ℂ) (l : ℂ)
    (ha : ∀ᶠ m in atTop, a m ≠ 0)
    (hdom : ∀ Q : Polynomial ℂ,
      Tendsto (fun m : ℕ => ‖Q.eval (2 * (m : ℂ)) / a m‖ * (4 : ℝ)^m) atTop (𝓝 0))
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      b m + U.eval (-(2 * (m : ℂ))) ≠ 0 ∧
      ‖(b m + U.eval (-(2 * (m : ℂ))))⁻¹‖ ≤ K * 4 ^ m)
    (hc : Tendsto c atTop (𝓝 0))
    (hP : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ε ≤ ‖P.eval (2 * (m : ℂ))‖) :
    (∀ᶠ m : ℕ in atTop, P.eval (2 * (m : ℂ)) * (a m + U.eval (2 * (m : ℂ))) *
      (b m + U.eval (-(2 * (m : ℂ)))) ≠ 0) ∧
    Tendsto (fun m : ℕ =>
      ((l * (m : ℂ)) * ((c m + V.eval (2 * (m : ℂ))) * V.eval (-(2 * (m : ℂ))))) /
      (P.eval (2 * (m : ℂ)) * (a m + U.eval (2 * (m : ℂ))) *
        (b m + U.eval (-(2 * (m : ℂ)))))) atTop (𝓝 0) := by
  obtain ⟨K, _, hB⟩ := hb
  obtain ⟨ε, hε, hfloor⟩ := hP
  let B : ℕ → ℂ := fun m => b m + U.eval (-(2 * (m : ℂ)))
  let D : ℕ → ℂ := fun m => 1 + U.eval (2 * (m : ℂ)) / a m
  have hD : Tendsto D atTop (𝓝 1) := by
    have ht : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [D, add_zero] using ht.add (sample_unweighted hdom U)
  have heq (m : ℕ) (hm : a m ≠ 0) :
      a m + U.eval (2 * (m : ℂ)) = D m * a m := by
    dsimp only [D]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm]
  constructor
  · filter_upwards [ha, hB, hfloor,
      hD.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with m ham hbm hpm hdm
    rw [heq m ham]
    exact mul_ne_zero (mul_ne_zero (norm_pos_iff.mp (hε.trans_le hpm))
      (mul_ne_zero hdm ham)) hbm.1
  have hdiv (Q : Polynomial ℂ) :
      Tendsto (fun m : ℕ => Q.eval (2 * (m : ℂ)) / a m / B m) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ =>
        ‖Q.eval (2 * (m : ℂ)) / a m‖ * (4 : ℝ)^m * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hdom Q).mul_const K
    apply sample_norm_bound ht
    filter_upwards [hB] with m hm
    calc
      ‖Q.eval (2 * (m : ℂ)) / a m / B m‖
          = ‖Q.eval (2 * (m : ℂ)) / a m‖ * ‖(B m)⁻¹‖ := by
            rw [div_eq_mul_inv, norm_mul]
      _ ≤ ‖Q.eval (2 * (m : ℂ)) / a m‖ * (K * 4 ^ m) :=
        mul_le_mul_of_nonneg_left hm.2 (norm_nonneg _)
      _ = _ := by ring
  let Q : Polynomial ℂ := C (l / 2) * X * V.comp (-X)
  have hQ (m : ℕ) :
      Q.eval (2 * (m : ℂ)) = (l * (m : ℂ)) * V.eval (-(2 * (m : ℂ))) := by
    simp only [Q, eval_mul, eval_C, eval_X, eval_comp, eval_neg]
    ring
  let L : ℕ → ℂ := fun m =>
    (l * (m : ℂ)) * ((c m + V.eval (2 * (m : ℂ))) * V.eval (-(2 * (m : ℂ))))
  have hL : Tendsto (fun m : ℕ => L m / a m / B m) atTop (𝓝 0) := by
    have ht := (hc.mul (hdiv Q)).add (hdiv (V * Q))
    rw [zero_mul, zero_add] at ht
    refine ht.congr' (Eventually.of_forall ?_)
    intro m
    simp only [L, eval_mul, hQ, div_eq_mul_inv]
    ring
  have hLP : Tendsto (fun m : ℕ => L m / a m / B m / P.eval (2 * (m : ℂ)))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ => ‖L m / a m / B m‖ / ε) atTop (𝓝 0) := by
      simpa only [norm_zero, zero_div] using hL.norm.div_const ε
    apply sample_norm_bound ht
    filter_upwards [hfloor] with m hm
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε hm
  have ht := hLP.div hD (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [ha] with m ham
  change L m / a m / B m / P.eval (2 * (m : ℂ)) / D m =
    L m / (P.eval (2 * (m : ℂ)) * (a m + U.eval (2 * (m : ℂ))) * B m)
  rw [heq m ham]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end OZDI.FixedPair
