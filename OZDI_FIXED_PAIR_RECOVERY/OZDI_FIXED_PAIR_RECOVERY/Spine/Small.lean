import OZDI_FIXED_PAIR_RECOVERY.Spine.Growth
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bound at the small positive branch

Only the constant perturbation −1 cancels the limiting value of zeta.
In that case the Dirichlet term at two gives a lower bound at every order.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

theorem zeta_nat_two_lower {n : ℕ} (hn : 1 < n) :
    ((2 : ℝ) ^ n)⁻¹ ≤ ‖riemannZeta (n : ℂ) - 1‖ := by
  let f : ℕ → ℝ := fun i => 1 / (i : ℝ) ^ n
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr hn
  have h12 : 1 + ((2 : ℝ) ^ n)⁻¹ ≤ ∑' i, f i := by
    have h := hs.sum_le_tsum ({1, 2} : Finset ℕ) (by
      intro i _
      dsimp only [f]
      positivity)
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
    simpa [f, one_div] using h
  have hz : riemannZeta (n : ℂ) = (((∑' i, f i) : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hn, Complex.ofReal_tsum]
    exact tsum_congr fun i => by simp [f]
  rw [hz]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  linarith only [h12]

private theorem shifted_poly_floor (U : Polynomial ℂ) (hU : 1 + U ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ε ≤ ‖1 + U.eval (-(2 * (m : ℂ)))‖ := by
  let P : Polynomial ℂ := 1 + U
  have hz : Tendsto (fun m : ℕ => ‖-(2 * (m : ℂ))‖) atTop atTop := by
    simp only [norm_neg, norm_mul, Complex.norm_two, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  by_cases hd : 0 < P.degree
  · refine ⟨1, zero_lt_one, ?_⟩
    have ht := P.tendsto_norm_atTop hd (z := fun m : ℕ => -(2 * (m : ℂ))) hz
    simpa only [P, eval_add, eval_one] using ht.eventually (eventually_ge_atTop 1)
  · have heq : P = C (P.coeff 0) := eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hn : P.coeff 0 ≠ 0 := by
      intro h
      exact hU (heq.trans (by rw [h, map_zero]))
    refine ⟨‖P.coeff 0‖, norm_pos_iff.mpr hn, Eventually.of_forall fun m => ?_⟩
    have hm : P.eval (-(2 * (m : ℂ))) = P.coeff 0 :=
      (congrArg (fun q : Polynomial ℂ => q.eval (-(2 * (m : ℂ)))) heq).trans eval_C
    have hv : 1 + U.eval (-(2 * (m : ℂ))) = P.coeff 0 := by
      simpa only [P, eval_add, eval_one] using hm
    exact le_of_eq (congrArg (fun z : ℂ => ‖z‖) hv.symm)

/-- Inverse growth at most a constant times 4^m, for any fixed polynomial
perturbation of the branch approaching one. -/
theorem small_branch_inverse (k : ℕ) (U : Polynomial ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ)) + U.eval (-(2 * (m : ℂ))) ≠ 0 ∧
      ‖(riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ)) + U.eval (-(2 * (m : ℂ))))⁻¹‖ ≤
        C * 4 ^ m := by
  by_cases hU : 1 + U = 0
  · have hu : U = -1 := eq_neg_of_add_eq_zero_right hU
    refine ⟨(2 : ℝ) ^ (2 * k + 1), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    rw [hu, eval_neg, eval_one, ← sub_eq_add_neg, norm_inv]
    have hl := zeta_nat_two_lower (show 1 < 2 * k + 1 + 2 * m by omega)
    rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hl
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hl
    have hp : 0 < ((2 : ℝ) ^ (2 * k + 1) * 4 ^ m)⁻¹ := by positivity
    refine ⟨norm_pos_iff.mp (hp.trans_le hl), ?_⟩
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le hp hl
  · obtain ⟨ε, hε, hfloor⟩ := shifted_poly_floor U hU
    have hp : 0 < ε / 2 := half_pos hε
    refine ⟨(ε / 2)⁻¹, inv_pos.mpr hp, ?_⟩
    have ht := (tendsto_pos_shift k).sub
      (show Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) from tendsto_const_nhds)
    have hs : ∀ᶠ m : ℕ in atTop,
        ‖riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ)) - 1‖ < ε / 2 :=
      ht.norm.eventually (gt_mem_nhds (by simpa only [sub_self, norm_zero] using hp))
    filter_upwards [hfloor, hs] with m hm hsmall
    let z := riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ))
    let u := U.eval (-(2 * (m : ℂ)))
    have hl : ε / 2 ≤ ‖z + u‖ := by
      have htri := norm_sub_norm_le (1 + u) (1 - z)
      rw [norm_sub_rev (1 : ℂ) z, show 1 + u - (1 - z) = z + u by ring] at htri
      change ε ≤ ‖1 + u‖ at hm
      change ‖z - 1‖ < ε / 2 at hsmall
      linarith only [hm, hsmall, htri]
    refine ⟨norm_pos_iff.mp (hp.trans_le hl), ?_⟩
    rw [norm_inv]
    have h4 : 1 ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    refine le_trans ?_ (le_mul_of_one_le_right (inv_pos.mpr hp).le h4)
    simpa only [one_div] using one_div_le_one_div_of_le hp hl

end OZDI.FixedPair
