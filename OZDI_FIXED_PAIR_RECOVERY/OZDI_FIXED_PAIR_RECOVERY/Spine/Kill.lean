import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination

/-!
# Elimination of the two polynomial perturbations

The positive and reflected Taylor expansions may change in finitely many
coefficients. The two identities at the even sample points force both changes
to vanish once the positive branch grows faster than every polynomial.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

private theorem nonzero_eval_floor (p : Polynomial ℂ) (hp : p ≠ 0)
    {z : ℕ → ℂ} (hz : Tendsto (fun m => ‖z m‖) atTop atTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m in atTop, ε ≤ ‖p.eval (z m)‖ := by
  by_cases hd : 0 < p.degree
  · exact ⟨1, zero_lt_one, (p.tendsto_norm_atTop hd hz).eventually (eventually_ge_atTop 1)⟩
  · have heq : p = C (p.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hn : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      exact heq.trans (by rw [h, map_zero])
    refine ⟨‖p.coeff 0‖, norm_pos_iff.mpr hn, Eventually.of_forall fun m => ?_⟩
    have hm : p.eval (z m) = p.coeff 0 :=
      (congrArg (fun q : Polynomial ℂ => q.eval (z m)) heq).trans eval_C
    exact le_of_eq (congrArg norm hm.symm)

private theorem zero_of_eval_limit (p : Polynomial ℂ) {z : ℕ → ℂ}
    (hz : Tendsto (fun m => ‖z m‖) atTop atTop)
    (ht : Tendsto (fun m => p.eval (z m)) atTop (𝓝 0)) : p = 0 := by
  by_contra hp
  obtain ⟨ε, hε, hfloor⟩ := nonzero_eval_floor p hp hz
  have hsmall : ∀ᶠ m in atTop, ‖p.eval (z m)‖ < ε :=
    ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))
  obtain ⟨m, hm, hn⟩ := (hfloor.and hsmall).exists
  exact (not_lt_of_ge hm) hn

theorem kill_V (V : Polynomial ℂ) (c : ℕ → ℂ)
    (hc : Tendsto c atTop (𝓝 0)) (hcne : ∀ᶠ m in atTop, c m ≠ 0)
    (hv : ∀ᶠ m in atTop, (c m + V.eval (2 * (m : ℂ))) * V.eval (-(2 * (m : ℂ))) = 0) :
    V = 0 := by
  have hpos : Tendsto (fun m : ℕ => ‖2 * (m : ℂ)‖) atTop atTop := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hneg : Tendsto (fun m : ℕ => ‖-(2 * (m : ℂ))‖) atTop atTop := by
    simpa only [norm_neg] using hpos
  by_contra hV
  obtain ⟨ε, hε, hfloor⟩ :=
    nonzero_eval_floor V hV (z := fun m : ℕ => -(2 * (m : ℂ))) hneg
  have heq : ∀ᶠ m in atTop, -c m = V.eval (2 * (m : ℂ)) := by
    filter_upwards [hfloor, hv, hcne] with m hm hvm _
    have hne : V.eval (-(2 * (m : ℂ))) ≠ 0 := norm_pos_iff.mp (hε.trans_le hm)
    have hsum := (mul_eq_zero.mp hvm).resolve_right hne
    linear_combination -hsum
  have ht : Tendsto (fun m : ℕ => V.eval (2 * (m : ℂ))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hc.neg.congr' heq
  exact hV (zero_of_eval_limit V (z := fun m : ℕ => 2 * (m : ℂ)) hpos ht)

/-- Polynomial rigidity at the even samples, with the growth and sample
identities separated from the algebraic conclusion. -/
theorem kill_polynomials (U V : Polynomial ℂ) (a b c : ℕ → ℂ)
    (ha : ∀ᶠ m in atTop, a m ≠ 0)
    (hdom : ∀ P : Polynomial ℂ, Tendsto (fun m : ℕ => P.eval (2 * (m : ℂ)) / a m) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 0))
    (hcne : ∀ᶠ m in atTop, c m ≠ 0)
    (hv : ∀ᶠ m in atTop, (c m + V.eval (2 * (m : ℂ))) * V.eval (-(2 * (m : ℂ))) = 0)
    (hu : ∀ᶠ m in atTop,
      (a m + U.eval (2 * (m : ℂ))) * (b m + U.eval (-(2 * (m : ℂ)))) = a m * b m) :
    U = 0 ∧ V = 0 := by
  have hpos : Tendsto (fun m : ℕ => ‖2 * (m : ℂ)‖) atTop atTop := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hneg : Tendsto (fun m : ℕ => ‖-(2 * (m : ℂ))‖) atTop atTop := by
    simpa only [norm_neg] using hpos
  constructor
  · apply zero_of_eval_limit U (z := fun m : ℕ => -(2 * (m : ℂ))) hneg
    have ht := (((hdom U).mul hb).neg).sub (hdom (U * U.comp (-X)))
    simp only [zero_mul, neg_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [ha, hu] with m ham hum
    simp only [eval_mul, eval_comp, eval_neg, eval_X]
    rw [div_mul_eq_mul_div, ← neg_div, ← sub_div, div_eq_iff ham]
    linear_combination -hum
  · exact kill_V V c hc hcne hv

end OZDI.FixedPair
