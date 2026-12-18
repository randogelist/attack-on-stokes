import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Linearity
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-!
# Finite moment-to-P-gradient interchange

The pointwise reconstruction is split into:
1. a single-row L-series term identity (logarithm and complex-power laws);
2. a predecessor-index coefficient identity ((n-1)+1=n and the
   von-Mangoldt zero at n=0).

The finite sum is then handled by the actual Mathlib theorem
LSeries.term_sum_apply. The infinite-series interchange is kept separate.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

open CX01OZDI

/-- The nth L-series summand of the principal logarithmic moment. -/
def principalMomentTerm (r : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term
    (LSeries.logMul^[r]
      (fun j : ℕ => (ArithmeticFunction.vonMangoldt j : ℂ))) s n

/-- The ordinary single-coordinate P-gradient Dirichlet coefficient,
including its von-Mangoldt weight. -/
def pGradientRowFunction (P : Poly) (i : Index) : ℕ → ℂ :=
  fun n =>
    if n = 0 then 0 else
      ((-Complex.log (n : ℂ)) ^ i.2 *
        ((ArithmeticFunction.vonMangoldt n : ℂ) * gradient P i)) /
        (n : ℂ) ^ (2 * i.1 + 3)

/-- Single-row term identity. The complex-log sign and the
shifted complex power are handled directly, following the existing
ordinary L-series coefficient calculation. -/
def PGradientSingleRowTermIdentity : Prop :=
  ∀ (P : Poly) (i : Index) (s : ℂ) (n : ℕ),
    gradient P i * ((-1 : ℂ) ^ i.2) *
      principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n =
    LSeries.term (pGradientRowFunction P i) s n

private theorem principalMoment_logMul (r : ℕ) (n : ℕ) :
    (LSeries.logMul^[r]
      (fun j : ℕ => (ArithmeticFunction.vonMangoldt j : ℂ))) n =
        Complex.log (n : ℂ) ^ r *
          (ArithmeticFunction.vonMangoldt n : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ', mul_assoc]

/-- The single-row identity is a direct LSeries term calculation; no
P-admission or AHVRPNT zero-measure input is used here. -/
theorem singleRowTermIdentity_derived :
    PGradientSingleRowTermIdentity := by
  intro P i s n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [principalMomentTerm, pGradientRowFunction]
  · simp only [principalMomentTerm, LSeries.term_of_ne_zero hn,
      principalMoment_logMul, pGradientRowFunction, if_neg hn]
    have hpow :
        (n : ℂ) ^ (s + (2 * i.1 + 3 : ℂ)) =
          (n : ℂ) ^ s * (n : ℂ) ^ (2 * i.1 + 3 : ℂ) :=
      Complex.cpow_add s (2 * i.1 + 3 : ℂ)
        (Nat.cast_ne_zero.mpr hn)
    rw [hpow]
    rw [← neg_one_mul (Complex.log (n : ℂ)), mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    ring

/-- Predecessor-index coefficient identity. At j>0 it is the definition
of coefficient after rewriting (j-1)+1=j. At j=0 the von-Mangoldt
factor vanishes. -/
def PGradientPredecessorCoefficientIdentity : Prop :=
  ∀ (P : Poly) (j : ℕ),
    (∑ i ∈ P.vars, pGradientRowFunction P i j) =
      (ArithmeticFunction.vonMangoldt j : ℂ) * coefficient P (j - 1)

/-- The predecessor identity is elementary: for j>0, the
P-coefficient at j-1 uses exactly the base j; at j=0 the Mangoldt
factor vanishes. -/
theorem predecessorCoefficientIdentity_derived :
    PGradientPredecessorCoefficientIdentity := by
  intro P j
  by_cases hj : j = 0
  · subst j
    simp [pGradientRowFunction, CX01OZDI.coefficient]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hpred := Nat.sub_add_cancel hj1
    have hreal : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast hpred
    have hcomplex : ((j - 1 : ℕ) : ℂ) + 1 = (j : ℂ) := by
      exact_mod_cast hpred
    have hrow (i : Index) :
        pGradientRowFunction P i j =
          (ArithmeticFunction.vonMangoldt j : ℂ) *
            (gradient P i *
              (((-Real.log (j : ℝ)) ^ i.2 : ℝ) : ℂ) /
              (j : ℂ) ^ (2 * i.1 + 3)) := by
      rw [pGradientRowFunction, if_neg hj]
      have hlog :
          Complex.log (j : ℂ) = (Real.log (j : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
      rw [hlog]
      simp only [Complex.cpow_natCast, div_eq_mul_inv]
      push_cast
      ring
    calc
      (∑ i ∈ P.vars, pGradientRowFunction P i j)
          = ∑ i ∈ P.vars,
              (ArithmeticFunction.vonMangoldt j : ℂ) *
                (gradient P i *
                  (((-Real.log (j : ℝ)) ^ i.2 : ℝ) : ℂ) /
                  (j : ℂ) ^ (2 * i.1 + 3)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hrow i
      _ = (ArithmeticFunction.vonMangoldt j : ℂ) *
            (∑ i ∈ P.vars,
              gradient P i *
                (((-Real.log (j : ℝ)) ^ i.2 : ℝ) : ℂ) /
                (j : ℂ) ^ (2 * i.1 + 3)) := by
              rw [Finset.mul_sum]
      _ = (ArithmeticFunction.vonMangoldt j : ℂ) *
            coefficient P (j - 1) := by
              rw [CX01OZDI.coefficient, hreal, hcomplex]


/-- Exact pointwise finite-moment identity: the finite shifted logarithmic
moment summand equals the corresponding von-Mangoldt Dirichlet term. -/
def PGradientPointwiseTermIdentity : Prop :=
  ∀ (P : Poly) (s : ℂ) (n : ℕ),
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) =
      LSeries.term (pGradientDirichletCoeff P) s n

/-- The finite polynomial pointwise identity follows from the single-row
term identity, the predecessor-index identity and finite linearity of
LSeries.term. -/
theorem pointwiseIdentity_of_rowIdentities
    (hSingle : PGradientSingleRowTermIdentity)
    (hPred : PGradientPredecessorCoefficientIdentity) :
    PGradientPointwiseTermIdentity := by
  intro P s n
  calc
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n)
        =
      ∑ i ∈ P.vars, LSeries.term (pGradientRowFunction P i) s n := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hSingle P i s n
    _ = LSeries.term (∑ i ∈ P.vars, pGradientRowFunction P i) s n := by
        rw [LSeries.term_sum_apply]
    _ = LSeries.term
          (fun j => (ArithmeticFunction.vonMangoldt j : ℂ) *
            coefficient P (j - 1)) s n := by
        congr 1
        funext j
        simpa only [Finset.sum_apply] using hPred P j

/-- Absolute summability of each principal logarithmic moment on
its right half-plane. This is derived below from Mathlib's von-Mangoldt
L-series convergence and invariance of the abscissa under logMul. -/
def PrincipalMomentSummability : Prop :=
  ∀ r : ℕ, ∀ s : ℂ, 1 < s.re →
    Summable (fun n : ℕ => principalMomentTerm r s n)

/-- The base von-Mangoldt L-series has abscissa at most one, since it is
summable at every real argument greater than one. -/
theorem vonMangoldt_abscissa_le_one :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by exact_mod_cast hy)

/-- Logarithmic multiplication preserves the abscissa of absolute
convergence. Hence every principal logarithmic moment is summable for
Re(s)>1, without an extra CX or AHVR input. -/
theorem principalMomentSummability_derived :
    PrincipalMomentSummability := by
  intro r s hs
  change LSeriesSummable
    (LSeries.logMul^[r]
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s
  have hab : LSeries.abscissaOfAbsConv
      (LSeries.logMul^[r]
        (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) < s.re := by
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact vonMangoldt_abscissa_le_one.trans_lt (by exact_mod_cast hs)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re hab


/-- Finite Fubini identity for the P-gradient moment family. -/
def PGradientFiniteMomentFubini : Prop :=
  ∀ (P : Poly) (s : ℂ), 1 < s.re →
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        (∑' n : ℕ, principalMomentTerm i.2
          (s + (2 * i.1 + 3 : ℕ)) n)) =
    (∑' n : ℕ,
      ∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n)

/-- Finite Fubini is now derived from individual moment summability.
No independent interchange assumption is required. -/
theorem finiteMomentFubini_of_summability
    (hMomentSummable : PrincipalMomentSummability) :
    PGradientFiniteMomentFubini := by
  intro P s hs
  symm
  let row : Index → ℕ → ℂ := fun i n =>
    gradient P i * ((-1 : ℂ) ^ i.2) *
      principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n
  have hrows : ∀ i ∈ P.vars, Summable (row i) := by
    intro i hi
    have hshift : 1 < (s + (2 * i.1 + 3 : ℕ)).re := by
      rw [Complex.add_re]
      have hnonneg : 0 ≤ ((2 * i.1 + 3 : ℕ) : ℂ).re := by
        exact_mod_cast (Nat.zero_le (2 * i.1 + 3))
      linarith
    have h := hMomentSummable i.2 (s + (2 * i.1 + 3 : ℕ)) hshift
    simpa [row, smul_eq_mul, mul_assoc] using
      h.const_smul (gradient P i * ((-1 : ℂ) ^ i.2))
  change (∑' n : ℕ, ∑ i ∈ P.vars, row i n) =
    ∑ i ∈ P.vars, ∑' n : ℕ, row i n
  exact Summable.tsum_finsetSum (s := P.vars) (f := row) hrows

/-- The P-gradient Dirichlet coefficient sequence is absolutely
summable at s=2. This follows by finite summation of the individually
summable shifted logarithmic moments and the pointwise row identity. -/
theorem pGradientDirichletCoeff_summable (P : Poly) :
    LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ) := by
  have hrows :
      ∀ i ∈ P.vars,
        Summable (fun n : ℕ =>
          gradient P i * ((-1 : ℂ) ^ i.2) *
            principalMomentTerm i.2
              ((2 : ℂ) + (2 * i.1 + 3 : ℕ)) n) := by
    intro i hi
    have hs : 1 < (((2 : ℂ) + (2 * i.1 + 3 : ℕ)).re) := by
      rw [Complex.add_re]
      norm_num
    have h := principalMomentSummability_derived i.2
      ((2 : ℂ) + (2 * i.1 + 3 : ℕ)) hs
    simpa only [smul_eq_mul, mul_assoc] using
      h.const_smul (gradient P i * ((-1 : ℂ) ^ i.2))
  have hsum :
      Summable (fun n : ℕ =>
        ∑ i ∈ P.vars,
          gradient P i * ((-1 : ℂ) ^ i.2) *
            principalMomentTerm i.2
              ((2 : ℂ) + (2 * i.1 + 3 : ℕ)) n) := by
    exact summable_sum hrows
  have hpoint := pointwiseIdentity_of_rowIdentities
    singleRowTermIdentity_derived predecessorCoefficientIdentity_derived
  have hcoeff :
      (fun n : ℕ =>
        ∑ i ∈ P.vars,
          gradient P i * ((-1 : ℂ) ^ i.2) *
            principalMomentTerm i.2
              ((2 : ℂ) + (2 * i.1 + 3 : ℕ)) n) =
      LSeries.term (pGradientDirichletCoeff P) (2 : ℂ) := by
    funext n
    simpa [pGradientDirichletCoeff] using hpoint P (2 : ℂ) n
  exact hsum.congr (fun n => congrFun hcoeff n)

/-- Exact finite-moment interchange between the abstract moment data
and the pointwise L-series summands. -/
def PGradientFiniteMomentInterchange
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ (P : Poly) (s : ℂ), 1 < s.re →
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        D.moment i.2 (s + (2 * i.1 + 3 : ℕ))) =
    (∑' n : ℕ,
      ∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n)

/-- The AHVR moment identity plus finite Fubini gives the exact
finite-moment interchange used by the P-gradient reconstruction. -/
theorem finiteMomentInterchange_of_fubini
    (D : PrincipalAHVRMomentData)
    (hFubini : PGradientFiniteMomentFubini) :
    PGradientFiniteMomentInterchange D := by
  intro P s hs
  have hshift (i : Index) :
      1 < (s + (2 * i.1 + 3 : ℕ)).re := by
    rw [Complex.add_re]
    have hnonneg : 0 ≤ ((2 * i.1 + 3 : ℕ) : ℂ).re := by
      exact_mod_cast (Nat.zero_le (2 * i.1 + 3))
    linarith
  have hmoment :
      (∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          D.moment i.2 (s + (2 * i.1 + 3 : ℕ))) =
      ∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          (∑' n : ℕ,
            principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.moment_eq_dirichlet i.2 (s + (2 * i.1 + 3 : ℕ)) (hshift i)]
    simpa [principalMomentTerm]
  rw [hmoment]
  exact hFubini P s hs


/-- Once the pointwise term identity, the AHVR moment identity and
finite Fubini are supplied, the finite moment combination is exactly
the P-gradient von-Mangoldt Dirichlet transform. -/
theorem pGradientMomentReconstruction_of_finite_interchange
    (D : PrincipalAHVRMomentData)
    (hPointwise : PGradientPointwiseTermIdentity)
    (hFubini : PGradientFiniteMomentFubini) :
    PGradientMomentReconstruction D := by
  intro P s hs
  have hInterchange :=
    finiteMomentInterchange_of_fubini D hFubini
  change pGradientMomentCombination D P s =
    pGradientVonMangoldtTransform P s
  unfold pGradientMomentCombination
  rw [hInterchange P s hs]
  rw [pGradientVonMangoldtTransform]
  apply tsum_congr
  intro n
  exact hPointwise P s n

#check principalMomentTerm
#check pGradientRowFunction
#check PGradientSingleRowTermIdentity
#check singleRowTermIdentity_derived
#check PGradientPredecessorCoefficientIdentity
#check pointwiseIdentity_of_rowIdentities
#check PrincipalMomentSummability
#check vonMangoldt_abscissa_le_one
#check principalMomentSummability_derived
#check finiteMomentFubini_of_summability
#check pGradientDirichletCoeff_summable
#check PGradientFiniteMomentFubini
#check finiteMomentInterchange_of_fubini
#check PGradientFiniteMomentInterchange
#check pGradientMomentReconstruction_of_finite_interchange

#print axioms singleRowTermIdentity_derived
#print axioms pointwiseIdentity_of_rowIdentities
#print axioms principalMomentSummability_derived
#print axioms finiteMomentFubini_of_summability
#print axioms pGradientDirichletCoeff_summable
#print axioms pGradientMomentReconstruction_of_finite_interchange

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
