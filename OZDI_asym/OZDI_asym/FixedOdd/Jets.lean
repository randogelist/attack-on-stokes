import OZDI_asym.main
import OZDI_asym.FixedOdd.Moments
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The positive logarithmic moments at the fixed odd argument three. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

theorem jet_at_three (n : ℕ) :
    shiftedJet 0 (0, n) = iteratedDeriv n riemannZeta (3 : ℂ) := by
  simp [shiftedJet, zetaJet]

/-- Every summand of the n-th derivative has the same sign. The atom
at one is retained, including when n = 0. -/
theorem jet_hasSum (n : ℕ) :
    HasSum (fun j : ℕ => kernel n 2 ((j : ℝ) + 1)) ‖shiftedJet 0 (0, n)‖ := by
  let f : ℕ → ℝ := fun j => kernel n 2 ((j : ℝ) + 1)
  let s : ℂ := (-1 : ℂ) ^ n * shiftedJet 0 (0, n)
  have hc : HasSum (fun j => (f j : ℂ)) s := by
    refine ((shiftedJet_hasSum 0 (0, n)).mul_left ((-1 : ℂ) ^ n)).congr_fun ?_
    intro j
    have hw : GP.weight j * GP.feature 0 n j = (-1 : ℝ) ^ n * f j := by
      change 1 / ((j : ℝ) + 1) ^ 3 *
          ((-Real.log ((j : ℝ) + 1)) ^ n / ((j : ℝ) + 1) ^ 0) =
        (-1 : ℝ) ^ n * (Real.log ((j : ℝ) + 1) ^ n / ((j : ℝ) + 1) ^ 3)
      rw [pow_zero, div_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [pow_zero, mul_one, hw, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, ← mul_assoc, ← mul_pow]
    simp
  have hr : HasSum f s.re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re hc
  have hnonneg : 0 ≤ s.re := by
    apply hr.nonneg
    intro j
    have hlog : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg j))
    exact div_nonneg (pow_nonneg hlog n)
      (pow_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) (2 + 1))
  have he : s = (s.re : ℂ) := hc.unique (Complex.hasSum_ofReal.mpr hr)
  have hn : ‖shiftedJet 0 (0, n)‖ = s.re := by
    calc
      ‖shiftedJet 0 (0, n)‖ = ‖s‖ := by simp [s, norm_mul, norm_pow]
      _ = ‖(s.re : ℂ)‖ := congrArg (fun z : ℂ => ‖z‖) he
      _ = s.re := Complex.norm_of_nonneg hnonneg
  rw [hn]
  exact hr

end Secondgen.Admission.FixedOdd

end
