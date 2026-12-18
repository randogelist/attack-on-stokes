import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-!
# PNT-DAI: exact joint moment backend

Reconstructs the finite logarithmic-moment combination and proves the
coefficient summability needed by the isolated PNT-DAI receiver.
The only hypothesis on D is its existing `PrincipalAHVRMomentData`
record law. No experimental moment-interchange module, numerical
relation admission, RH, or external AHVR witness is imported.

The finite interchange is handled at the `HasSum` level: multiply
individual convergent series, sum over the finite vars set, and then
rewrite the coefficient sequence by an exact pointwise identity.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open CX01OZDI
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open scoped BigOperators

private def jointLambda : ℕ → ℂ :=
  fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

/-- Use exactly the coefficient family in `PrincipalAHVRMomentData`. -/
private def jointMomentCoeff (r : ℕ) : ℕ → ℂ :=
  fun n => Complex.log (n : ℂ) ^ r * jointLambda n

private theorem jointMomentCoeff_eq_iterate (r : ℕ) :
    jointMomentCoeff r = (LSeries.logMul^[r]) jointLambda := by
  induction r with
  | zero =>
      funext n
      simp [jointMomentCoeff]
  | succ r ih =>
      rw [Function.iterate_succ_apply', ← ih]
      funext n
      simp only [jointMomentCoeff, LSeries.logMul, pow_succ', mul_assoc]

private theorem jointLambda_abscissa :
    LSeries.abscissaOfAbsConv jointLambda ≤ 1 := by
  -- The Mathlib lemma quantifies over a real abscissa, not an EReal metavariable.
  change LSeries.abscissaOfAbsConv jointLambda ≤ ((1 : ℝ) : EReal)
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := (1 : ℝ)) ?_
  intro y hy
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt
    (show 1 < (y : ℂ).re by simpa only [Complex.ofReal_re] using hy)

/-- Ordinary principal logarithmic moments are summable for `Re s > 1`. -/
private theorem jointLogMomentSummable (r : ℕ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (jointMomentCoeff r) s := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [jointMomentCoeff_eq_iterate, LSeries.absicssaOfAbsConv_logPowMul]
  exact jointLambda_abscissa.trans_lt (by exact_mod_cast hs)

private theorem jointShift_gt_one (s : ℂ) (hs : 1 < s.re) (k : ℕ) :
    1 < (s + (((2 * k + 3 : ℕ) : ℂ))).re := by
  simp only [Complex.add_re, Complex.natCast_re]
  exact lt_of_lt_of_le hs (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- One complete shifted row, including its evaluated gradient and sign. -/
private def jointMomentRow (P : Poly) (i : Index) (s : ℂ) : ℕ → ℂ :=
  fun n => gradient P i * ((-1 : ℂ) ^ i.2) *
    LSeries.term (jointMomentCoeff i.2) (s + (((2 * i.1 + 3 : ℕ) : ℂ))) n

private theorem jointRowHasSum (D : PrincipalAHVRMomentData)
    (P : Poly) (i : Index) (s : ℂ) (hs : 1 < s.re) :
    HasSum (jointMomentRow P i s)
      (gradient P i * ((-1 : ℂ) ^ i.2) *
        D.moment i.2 (s + (((2 * i.1 + 3 : ℕ) : ℂ)))) := by
  let w : ℂ := s + (((2 * i.1 + 3 : ℕ) : ℂ))
  have hw : 1 < w.re := jointShift_gt_one s hs i.1
  have hsum : LSeriesHasSum (jointMomentCoeff i.2) w
      (D.moment i.2 w) := by
    rw [D.moment_eq_dirichlet i.2 w hw]
    change LSeriesHasSum (jointMomentCoeff i.2) w
      (LSeries (jointMomentCoeff i.2) w)
    exact (jointLogMomentSummable i.2 w hw).LSeriesHasSum
  change HasSum (LSeries.term (jointMomentCoeff i.2) w) (D.moment i.2 w) at hsum
  exact hsum.mul_left (gradient P i * ((-1 : ℂ) ^ i.2))

/-- The nonzero-index pointwise row identity, with the complex cast of the
natural shift kept explicit. This avoids an invalid rewrite between a
complex expression `2*(↑k)+3` and the cast of the natural exponent. -/
private theorem jointMomentRow_term_ne_zero
    (P : Poly) (i : Index) (s : ℂ) (n : ℕ) (hn : n ≠ 0) :
    jointMomentRow P i s n =
      ((jointLambda n *
          (gradient P i * (((-Real.log (n : ℝ)) ^ i.2 : ℝ) : ℂ) /
            (n : ℂ) ^ (2 * i.1 + 3))) / (n : ℂ) ^ s) := by
  have hx : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold jointMomentRow
  rw [LSeries.term_of_ne_zero hn]
  change gradient P i * ((-1 : ℂ) ^ i.2) *
      ((Complex.log (n : ℂ) ^ i.2 * jointLambda n) /
        (n : ℂ) ^ (s + (((2 * i.1 + 3 : ℕ) : ℂ)))) = _
  have hpow :
      (n : ℂ) ^ (s + (((2 * i.1 + 3 : ℕ) : ℂ))) =
        (n : ℂ) ^ s * (n : ℂ) ^ (2 * i.1 + 3 : ℕ) := by
    rw [Complex.cpow_add s ((2 * i.1 + 3 : ℕ) : ℂ) hx, Complex.cpow_natCast]
  rw [hpow]
  have hlog : (((-Real.log (n : ℝ)) ^ i.2 : ℝ) : ℂ) =
      (-1 : ℂ) ^ i.2 * (Complex.log (n : ℂ)) ^ i.2 := by
    rw [Complex.ofReal_pow, Complex.ofReal_neg, Complex.natCast_log]
    rw [show -(Complex.log (n : ℂ)) =
        (-1 : ℂ) * Complex.log (n : ℂ) by ring, mul_pow]
  rw [hlog]
  -- After the two exact power/log identities, both sides differ only
  -- by the order and bracketing of their multiplicative factors.
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Exact pointwise finite-row sum. The zero index vanishes by the
L-series term convention, and at nonzero indices the predecessor is
rewritten to the original positive integer before doing field algebra. -/
private theorem jointPointwise (P : Poly) (s : ℂ) (n : ℕ) :
    (∑ i ∈ P.vars, jointMomentRow P i s n) =
      LSeries.term (pGradientDirichletCoeff P) s n := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [jointMomentRow]
  · have hpred : n - 1 + 1 = n :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
    have hreal : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast hpred
    have hcomplex : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      exact_mod_cast hpred
    rw [LSeries.term_of_ne_zero hn]
    change (∑ i ∈ P.vars, jointMomentRow P i s n) =
      (jointLambda n * coefficient P (n - 1)) / (n : ℂ) ^ s
    unfold coefficient
    rw [hreal, hcomplex, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    exact jointMomentRow_term_ne_zero P i s n hn

/-- Exact finite moment reconstruction and summability in one `HasSum` theorem. -/
theorem jointMomentHasSum (D : PrincipalAHVRMomentData) (P : Poly)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (pGradientDirichletCoeff P) s
      (pGradientMomentCombination D P s) := by
  classical
  have hrows : ∀ i ∈ P.vars,
      HasSum (jointMomentRow P i s)
        (gradient P i * ((-1 : ℂ) ^ i.2) *
          D.moment i.2 (s + (((2 * i.1 + 3 : ℕ) : ℂ)))) :=
    fun i _ => jointRowHasSum D P i s hs
  have hfinite : HasSum (fun n : ℕ => ∑ i ∈ P.vars, jointMomentRow P i s n)
      (pGradientMomentCombination D P s) := by
    unfold pGradientMomentCombination
    exact hasSum_sum hrows
  have hpoint : (fun n : ℕ => ∑ i ∈ P.vars, jointMomentRow P i s n) =
      LSeries.term (pGradientDirichletCoeff P) s := funext (jointPointwise P s)
  change HasSum (LSeries.term (pGradientDirichletCoeff P) s)
    (pGradientMomentCombination D P s)
  rw [← hpoint]
  exact hfinite

/-- The receiver's exact reconstruction premise is a theorem for every
inhabitant of the moment-data structure, not an additional CX input. -/
theorem jointMomentReconstruction (D : PrincipalAHVRMomentData) :
    PGradientMomentReconstruction D := by
  intro P s hs
  exact (jointMomentHasSum D P s hs).LSeries_eq.symm

/-- Summability on the canonical arithmetic moment instance, independent
of any admission assumption or external AHVR instance. -/
theorem jointCoeffSummable (P : CX01OZDI.Poly) :
    LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  exact (jointMomentHasSum canonicalPrincipalMomentData P (2 : ℂ) hs).LSeriesSummable

#check jointMomentHasSum
#check jointMomentReconstruction
#check jointCoeffSummable
#print axioms jointMomentHasSum
#print axioms jointMomentReconstruction
#print axioms jointCoeffSummable

end FDSNOZDITransfer.PreLean.DAI
