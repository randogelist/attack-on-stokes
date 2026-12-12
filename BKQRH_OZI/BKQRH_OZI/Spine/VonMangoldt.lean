import BKQRH_OZI.Spine.Density
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePolynomial

/-!
# From von Mangoldt cancellation to prime averages

The two errors come from higher prime powers and from replacing log p by
log X. Both have total mass o(X) by the ordinary prime number theorem.
The estimates hold for every sequence of phases of modulus one.
-/

noncomputable section
namespace BKQ
open Filter Asymptotics
open ArithmeticFunction hiding log id
open scoped BigOperators Topology Chebyshev

/-- Polynomial cancellation for the von Mangoldt function, with the
upper endpoint included and normalization by X. -/
def MangoldtPolynomialWeyl : Prop :=
  ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 0 X,
      (Λ n : ℂ) * phaseChar 1 (Q.eval (n : ℝ))) / (X : ℂ)) atTop (𝓝 0)

private def mangoldtError (X : ℕ) : ℝ :=
  (ψ X - θ X) + (((Nat.primesLE X).card : ℝ) * Real.log X - θ X)

private theorem mangoldtError_limit :
    Tendsto (fun X => mangoldtError X / (X : ℝ)) atTop (𝓝 0) := by
  have hn : ∀ᶠ x : ℝ in atTop, x ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => hx.ne'
  have hp : Tendsto (fun X : ℕ => ψ X / (X : ℝ)) atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one hn).mp WeakPNT'').comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun X : ℕ => θ X / (X : ℝ)) atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one hn).mp chebyshev_asymptotic).comp
      tendsto_natCast_atTop_atTop
  simpa only [mangoldtError, add_div, sub_div, sub_self, zero_add] using
    (hp.sub ht).add (all_prime_count_limit.sub ht)

private theorem mangoldtError_bound (X : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    ‖(∑ n ∈ Finset.Icc 0 X, (Λ n : ℂ) * f n) -
        (∑ p ∈ Nat.primesLE X, (Real.log X : ℂ) * f p)‖ ≤ mangoldtError X := by
  have hc : ((Nat.primesLE X).card : ℝ) * Real.log X =
      ∑ _p ∈ Nat.primesLE X, Real.log X := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [mangoldtError, hc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_zero]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  by_cases h : n.Prime
  · have hlog : Real.log n ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
    simp only [if_pos h, vonMangoldt_apply_prime h, sub_self, zero_add,
      ← sub_mul, ← Complex.ofReal_sub, norm_mul, hf, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub, le_refl]
  · simp only [if_neg h, sub_zero, add_zero, norm_mul, hf, mul_one,
      Complex.norm_of_nonneg (vonMangoldt_nonneg (n := n)), le_refl]

private theorem logWeighted_prime_limit (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (h : Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 0 X, (Λ n : ℂ) * f n) / (X : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ =>
      (∑ p ∈ Nat.primesLE X, (Real.log X : ℂ) * f p) / (X : ℂ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 0 X, (Λ n : ℂ) * f n) / (X : ℂ) -
      (∑ p ∈ Nat.primesLE X, (Real.log X : ℂ) * f p) / (X : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ mangoldtError_limit
    intro X
    rw [← sub_div, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mangoldtError_bound X f hf) (Nat.cast_nonneg _)
  simpa only [sub_sub_cancel, sub_zero] using h.sub hd

/-- The prime number theorem removes the weights, including contributions
from proper prime powers. The cancellation hypothesis is kept explicit. -/
theorem primePolynomialWeyl_of_mangoldt
    (hw : MangoldtPolynomialWeyl) : PrimePolynomialWeyl := by
  intro Q hQ hirr
  let f (n : ℕ) := phaseChar 1 (Q.eval (n : ℝ))
  have hf : ∀ n, ‖f n‖ = 1 := by
    intro n
    unfold f phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hnum := logWeighted_prime_limit f hf (hw Q hQ hirr)
  have hden : Tendsto (fun X : ℕ =>
      ((Nat.primesLE X).card : ℂ) * (Real.log X : ℂ) / (X : ℂ)) atTop (𝓝 1) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one] using Filter.tendsto_ofReal_iff.mpr all_prime_count_limit
  have hlim := hnum.div hden one_ne_zero
  rw [zero_div] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hn : (X : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hX).ne'
  have hl : (Real.log X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hx).ne'
  have hp : primeWindow 0 X = Nat.primesLE X := by
    ext p
    simp [primeWindow, Nat.primesLE_eq_filter_range]
  unfold f
  rw [Pi.div_apply, div_div_div_cancel_right₀ hn, ← Finset.mul_sum, mul_comm (Real.log X : ℂ),
    mul_div_mul_right _ _ hl, hp]

end BKQ
end
