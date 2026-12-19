import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Values on the right of the functional equation

Tannery's theorem gives the limit at positive integer arguments. The
Dirichlet series is dominated by the summable inverse squares and only
the coefficient at one survives. Neither limit uses a zero-free region.
-/

noncomputable section

open Filter
open scoped Topology

namespace OZDI.FixedPair

theorem tendsto_zeta_nat :
    Tendsto (fun n : ℕ => riemannZeta (n : ℂ)) atTop (𝓝 1) := by
  let f : ℕ → ℕ → ℂ := fun n j => 1 / (j : ℂ) ^ n
  let g : ℕ → ℂ := fun j => if j = 1 then 1 else 0
  have hg : (∑' j, g j) = 1 := by simp [g, tsum_ite_eq]
  have hpt : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)) := by
    intro j
    by_cases hj : j = 1
    · subst j
      simpa [f, g] using
        (show Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) from tendsto_const_nhds)
    · have hsmall : ‖(j : ℂ)⁻¹‖ < 1 := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · rw [norm_inv, Complex.norm_natCast]
          apply inv_lt_one_of_one_lt₀
          exact_mod_cast (show 1 < j by omega)
      simp only [f, g, if_neg hj, one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall
  have hbound : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ 1 / (j : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn j
    dsimp only [f]
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    by_cases hj : j = 0
    · simp [hj, show n ≠ 0 by omega]
    · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      exact one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le zero_lt_one hj1) _)
        (pow_le_pow_right₀ hj1 hn)
  have hsum : Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (∑' j, g j)) :=
    tendsto_tsum_of_dominated_convergence (f := f) (g := g)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))) hpt hbound
  rw [hg] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  exact (zeta_nat_eq_tsum_of_gt_one hn).symm

theorem tendsto_pos_shift (k : ℕ) :
    Tendsto (fun m : ℕ => riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 2 * k + 1 + 2 * m) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using tendsto_zeta_nat.comp h

theorem tendsto_neg_numerator (k : ℕ) :
    Tendsto (fun m : ℕ => riemannZeta (-(2 * (k : ℂ)) + 2 * (m : ℂ)))
      atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 2 * m - 2 * k) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop (n + k)] with m hm
    omega
  apply (tendsto_zeta_nat.comp h).congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  simp only [Function.comp_apply, Nat.cast_sub (show 2 * k ≤ 2 * m by omega),
    Nat.cast_mul, Nat.cast_ofNat, sub_eq_neg_add]

theorem tendsto_neg_shift (k : ℕ) :
    Tendsto (fun m : ℕ => riemannZeta (-(2 * (k : ℂ)) + 2 * (m : ℂ)) /
      (2 * (m : ℂ))) atTop (𝓝 0) := by
  have h := (tendsto_neg_numerator k).mul
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const ((2 : ℂ)⁻¹))
  simpa only [div_eq_mul_inv, mul_inv_rev, zero_mul, mul_zero] using h

theorem eventually_neg_shift_ne (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, riemannZeta (-(2 * (k : ℂ)) + 2 * (m : ℂ)) /
      (2 * (m : ℂ)) ≠ 0 := by
  filter_upwards [(tendsto_neg_numerator k).eventually
    (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)), eventually_gt_atTop (0 : ℕ)]
      with m hm hm0
  exact div_ne_zero hm (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm0.ne'))

end OZDI.FixedPair
