import FRONTIER_PRIME.Euler.LogCells

/-! In log absolute values the Gaussian cells have precisely the Jacobian
and powers of two prescribed by the real and complex places. -/
namespace FrontierPrime.Expanded
open MeasureTheory
set_option autoImplicit false
noncomputable section

variable {r c : ℕ}

def archShift (u : LogSpace r c) : LogSpace r c :=
  (fun i => u.1 i + Real.log Real.pi / 2,
   fun j => 2 * u.2 j + Real.log (2 * Real.pi))

def weightedLog (u : LogSpace r c) : ℝ :=
  (∑ i, u.1 i) + 2 * (∑ j, u.2 j)

def minkowskiSquare (u : LogSpace r c) : ℝ :=
  (∑ i, Real.exp (2 * u.1 i)) + 2 * (∑ j, Real.exp (2 * u.2 j))

theorem logParameter_shift (δ : ℝ) (N : ℕ) (u : LogSpace r c) :
    logParameter δ N (archShift u) =
      weightedLog u + δ / 2 - Real.log (N : ℝ) := by
  simp only [logParameter, archExponent, archShift, weightedLog, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  ring

private theorem real_kernel_shift (y : ℝ) :
    gammaKernel (1 / 2) (y + Real.log Real.pi / 2) =
      2 * Real.exp (-Real.pi * Real.exp (2 * y)) := by
  unfold gammaKernel
  rw [show (y + Real.log Real.pi / 2) / (1 / 2) = Real.log Real.pi + 2 * y by ring,
    Real.exp_add, Real.exp_log Real.pi_pos, neg_mul, one_div, inv_inv]

private theorem complex_kernel_shift (y : ℝ) :
    gammaKernel 1 (2 * y + Real.log (2 * Real.pi)) =
      Real.exp (-(2 * Real.pi) * Real.exp (2 * y)) := by
  unfold gammaKernel
  rw [inv_one, one_mul, div_one, add_comm, Real.exp_add, Real.exp_log (by positivity), neg_mul]

theorem logWeight_shift (u : LogSpace r c) :
    logWeight (archShift u) = (2 : ℝ)^r * Real.exp (-Real.pi * minkowskiSquare u) := by
  simp only [logWeight, archShift, real_kernel_shift, complex_kernel_shift,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  rw [mul_assoc, ← Real.exp_add]
  unfold minkowskiSquare
  ring_nf

theorem normalized_integrand (δ : ℝ) (N : ℕ) (u : LogSpace r c) (x : ℝ) :
    (2 : ℝ)^c * (logWeight (archShift u) * Real.exp (x * logParameter δ N (archShift u))) =
      (2 : ℝ)^(r+c) * Real.exp (-Real.pi * minkowskiSquare u) *
        Real.exp (x * (weightedLog u + δ / 2 - Real.log (N : ℝ))) := by
  rw [logWeight_shift, logParameter_shift, pow_add]
  ring

end
end FrontierPrime.Expanded
