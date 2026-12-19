import OZDI_asym.FixedOdd
import OZDI_asym.FixedOddSharp.Ratio

/-! Alternating signs and cancellation between consecutive derivatives at three. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- Restore the sign of each logarithmic moment before summing the series. -/
private theorem signed_jet (n : ℕ) :
    iteratedDeriv n riemannZeta (3 : ℂ) = (-1 : ℂ) ^ n * (size n : ℂ) := by
  let f : ℕ → ℝ := fun j => kernel n 2 ((j : ℝ) + 1)
  have hr : HasSum f (size n) := by
    have h := jet_hasSum n
    rw [jet_at_three n] at h
    exact h
  have hc : HasSum (fun j => (f j : ℂ)) (size n : ℂ) := Complex.hasSum_ofReal.mpr hr
  refine (jet_at_three n).symm.trans ((shiftedJet_hasSum 0 (0, n)).unique ?_)
  refine (hc.mul_left ((-1 : ℂ) ^ n)).congr_fun ?_
  intro j
  have hw : GP.weight j * GP.feature 0 n j = (-1 : ℝ) ^ n * f j := by
    change 1 / ((j : ℝ) + 1) ^ 3 *
        ((-Real.log ((j : ℝ) + 1)) ^ n / ((j : ℝ) + 1) ^ 0) =
      (-1 : ℝ) ^ n * (Real.log ((j : ℝ) + 1) ^ n / ((j : ℝ) + 1) ^ 3)
    rw [pow_zero, div_one, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [pow_zero, mul_one, hw, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]

/-- The two leading pole terms cancel with coefficient (n + 1) / 2. -/
theorem cancellation_norm (n : ℕ) (hn : 20 ≤ n) :
    ‖consecutive n 1 + ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) * consecutive n 0‖ <
      (2 / 5 : ℝ) * scale n := by
  let a := ((n : ℝ) + 1) / 2
  have hc : consecutive n 1 + (a : ℂ) * consecutive n 0 =
      (-1 : ℂ) ^ (n + 1) * ((size (n + 1) - a * size n : ℝ) : ℂ) := by
    change iteratedDeriv (n + 1) riemannZeta (3 : ℂ) +
      (a : ℂ) * iteratedDeriv n riemannZeta (3 : ℂ) = _
    rw [signed_jet (n + 1), signed_jet n, Complex.ofReal_sub, Complex.ofReal_mul,
      pow_succ (-1 : ℂ) n]
    ring
  have hx := (ratio_bounds n hn).1
  have he : size (n + 1) - a * size n = (size (n + 1) / size n - a) * size n := by
    rw [sub_mul, div_mul_cancel₀ _ hx.ne']
  change ‖consecutive n 1 + (a : ℂ) * consecutive n 0‖ < _
  rw [hc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, he, abs_mul, abs_of_pos hx]
  calc
    _ < 1 / 16 * size n := mul_lt_mul_of_pos_right (sharp_ratio n hn) hx
    _ < _ := by linarith only [(size_bounds n hn).2, scale_pos n]

end Secondgen.Admission.FixedOdd

end
