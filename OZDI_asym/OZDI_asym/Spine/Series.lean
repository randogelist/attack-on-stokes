import PreLean.Spine.Admission.PArithmetic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity

/-! Dirichlet coefficients of polynomials in the actual translated odd jets. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym

abbrev Test := MvPolynomial Index ℂ

/-- Coordinate coefficients at the positive integer n + 1. -/
def jetAF (i : Index) : ArithmeticFunction ℂ :=
  ⟨(fun n => match n with
    | 0 => 0
    | j + 1 => ((GP.weight j * GP.feature i.1 i.2 j : ℝ) : ℂ)), rfl⟩

theorem jetAF_succ (i : Index) (n : ℕ) :
    jetAF i (n + 1) = ((GP.weight n * GP.feature i.1 i.2 n : ℝ) : ℂ) := rfl

/-- Products on this side are Dirichlet convolutions. -/
def coefficients (P : Test) : ArithmeticFunction ℂ := MvPolynomial.aeval jetAF P

/-- A common translation by 2r of all odd arguments. -/
def value (P : Test) (r : ℕ) : ℂ := MvPolynomial.aeval (shiftedJet r) P

private theorem term_succ (f : ArithmeticFunction ℂ) (r n : ℕ) :
    LSeries.term f ((2 * r : ℕ) : ℂ) (n + 1) =
      f (n + 1) * (point n : ℂ) ^ r := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_natCast, pow_mul]
  simp only [point, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  rw [one_div, inv_pow, div_eq_mul_inv]

theorem jet_hasSum (i : Index) (r : ℕ) :
    LSeriesHasSum (jetAF i) ((2 * r : ℕ) : ℂ) (shiftedJet r i) := by
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero]
  refine (shiftedJet_hasSum r i).congr_fun ?_
  intro n
  rw [term_succ, jetAF_succ]

private theorem const_hasSum (c s : ℂ) :
    LSeriesHasSum (algebraMap ℂ (ArithmeticFunction ℂ) c) s c := by
  have h : LSeriesHasSum LSeries.delta s 1 := by
    unfold LSeriesHasSum
    rw [show LSeries.term LSeries.delta s = (fun n : ℕ => if n = 1 then 1 else 0)
          from funext (LSeries.term_delta s)]
    exact hasSum_ite_eq (1 : ℕ) (1 : ℂ)
  rw [Algebra.algebraMap_eq_smul_one]
  change LSeriesHasSum (c • LSeries.delta) s c
  simpa only [mul_one] using LSeriesHasSum.smul c h

theorem polynomial_hasSum (P : Test) (r : ℕ) :
    LSeriesHasSum (coefficients P) ((2 * r : ℕ) : ℂ) (value P r) := by
  unfold coefficients value
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact const_hasSum c _
  | add P Q hp hq =>
    rw [map_add, map_add]
    exact LSeriesHasSum.add hp hq
  | mul_X P i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ArithmeticFunction.LSeriesHasSum_mul hp (jet_hasSum i r)

/-- The GP leading-limit theorem indexes the first Dirichlet term by zero. -/
theorem moment_hasSum (P : Test) (r : ℕ) :
    HasSum (fun n : ℕ => coefficients P (n + 1) * (point n : ℂ) ^ r) (value P r) := by
  have h := polynomial_hasSum P r
  unfold LSeriesHasSum at h
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at h
  exact h.congr_fun (fun n => (term_succ (coefficients P) r n).symm)

theorem coefficients_summable (P : Test) :
    Summable (fun n : ℕ => ‖coefficients P (n + 1)‖) := by
  apply summable_norm_iff.mpr
  simpa only [pow_zero, mul_one] using (moment_hasSum P 0).summable

end Secondgen.Admission.OZDIAsym

end
