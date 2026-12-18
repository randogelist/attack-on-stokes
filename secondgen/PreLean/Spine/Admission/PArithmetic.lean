import PreLean.Spine.Admission.PAtoms
import PreLean.Foundations.A4DirichletSeriesJets

/-!
# Shifted zeta jets as moments of the differential P-functional

The GP atom indexed by n corresponds to the Dirichlet term at n + 1.
Shifting the odd zeta argument by 2r multiplies this term by (n + 1)⁻²ʳ.
-/

namespace Secondgen.Admission

open Secondgen.Foundations.A4

/-- A single GP feature as a Dirichlet term, including the logarithmic sign. -/
theorem shifted_term (k m r n : ℕ) :
    ((GP.weight n * GP.feature k m n : ℝ) : ℂ) * (point n : ℂ) ^ r =
      (-1 : ℂ) ^ m * LSeries.term (fun j => Complex.log (j : ℂ) ^ m)
        ((2 * (k + r) + 3 : ℕ) : ℂ) (n + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_natCast]
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  simp only [GP.weight, GP.feature, point, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_log hn, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_succ]
  rw [div_pow, one_pow, div_mul_div_comm, div_mul_div_comm, one_mul, mul_one,
    ← pow_mul, ← pow_add, ← pow_add, show 3 + 2 * k + 2 * r = 2 * (k + r) + 3 by ring,
    neg_eq_neg_one_mul, mul_pow, mul_div_assoc]

/-- The sign of the logarithmic derivative is included in the GP feature. -/
theorem shiftedJet_hasSum (r : ℕ) (i : Index) :
    HasSum (fun n => ((GP.weight n * GP.feature i.1 i.2 n : ℝ) : ℂ) * (point n : ℂ) ^ r)
      (shiftedJet r i) := by
  let s : ℂ := ((2 * (i.1 + r) + 3 : ℕ) : ℂ)
  have hs : 1 < s.re := by
    unfold s
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < 2 * (i.1 + r) + 3 by omega)
  have h := (zeta_log_summable i.2 hs).LSeriesHasSum
  unfold LSeriesHasSum at h
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at h
  rw [show shiftedJet r i = iteratedDeriv i.2 riemannZeta s by
        simp [shiftedJet, zetaJet, s], zeta_iteratedDeriv i.2 hs]
  exact (h.mul_left ((-1 : ℂ) ^ i.2)).congr_fun (shifted_term i.1 i.2 r)

/-- Finite linear combinations of the coordinate series preserve their sums. -/
theorem shifted_moment_hasSum (I : Finset Index) (p : Poly) (r : ℕ) :
    HasSum (fun n => beta I p n * (point n : ℂ) ^ r) (PFunctional I p (shiftedJet r)) := by
  simp only [beta, Finset.sum_mul, PFunctional, mul_assoc]
  apply hasSum_sum
  intro i _
  exact (shiftedJet_hasSum r i).mul_left (gradient p i)

theorem beta_summable (I : Finset Index) (p : Poly) :
    Summable (fun n => ‖beta I p n‖) := by
  apply summable_norm_iff.mpr
  simpa only [pow_zero, mul_one] using (shifted_moment_hasSum I p 0).summable

theorem shifted_moment (I : Finset Index) (p : Poly) (r : ℕ) :
    PFunctional I p (shiftedJet r) = ∑' n : ℕ, beta I p n * (point n : ℂ) ^ r :=
  (shifted_moment_hasSum I p r).tsum_eq.symm

end Secondgen.Admission
