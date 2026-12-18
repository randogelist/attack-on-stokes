import FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure

/-!
# Independent PNT-DAI converse and moment-instance invariance

All statements below use the existing relation-sensitive PNT_DAI
receiver.  The converse requires no moment reconstruction, coefficient
summability, or prime-row independence, and no new conjectural premise.
Instance invariance is only for records satisfying their exact defining
Dirichlet-series law.  It does not construct an external spectral
AHVR instance or assert equality outside the stipulated half-plane.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open CX01OZDI
open scoped BigOperators

/-- The arithmetic law fixes every admissible principal moment in
its stipulated half-plane, independently of the chosen record. -/
theorem principalMoment_eq_of_gt_one (D E : PrincipalAHVRMomentData)
    (r : ℕ) (s : ℂ) (hs : 1 < s.re) :
    D.moment r s = E.moment r s :=
  (D.moment_eq_dirichlet r s hs).trans
    (E.moment_eq_dirichlet r s hs).symm

/-- Consequently the finite, shifted gradient moment combination is
also independent of the chosen admissible moment record. -/
theorem pGradientMomentCombination_eq_of_gt_one
    (D E : PrincipalAHVRMomentData) (P : CX01OZDI.Poly)
    (s : ℂ) (hs : 1 < s.re) :
    pGradientMomentCombination D P s = pGradientMomentCombination E P s := by
  classical
  unfold pGradientMomentCombination
  apply Finset.sum_congr rfl
  intro i hi
  have hshift : 1 < (s + (((2 * i.1 + 3 : ℕ) : ℂ))).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    exact lt_of_lt_of_le hs (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [principalMoment_eq_of_gt_one D E i.2 _ hshift]

/-- The conjectural admission is invariant between any two existing
admissible moment records. -/
theorem PNT_DAI_iff_of_moment_data (D E : PrincipalAHVRMomentData) :
    PNT_DAI D ↔ PNT_DAI E := by
  constructor
  · intro h P hP s hs
    rw [← pGradientMomentCombination_eq_of_gt_one D E P s hs]
    exact h P hP s hs
  · intro h P hP s hs
    rw [pGradientMomentCombination_eq_of_gt_one D E P s hs]
    exact h P hP s hs

/-- In particular, admission for any existing admissible record is
equivalent to admission for the canonical arithmetic record. -/
theorem PNT_DAI_canonical_iff (D : PrincipalAHVRMomentData) :
    PNT_DAI D ↔ PNT_DAI canonicalPrincipalMomentData :=
  PNT_DAI_iff_of_moment_data D canonicalPrincipalMomentData

/-- Algebraic independence forces each polynomial relation to be the
zero polynomial, hence its gradient and every shifted moment vanish.
No arithmetic backend hypotheses are required in this direction. -/
theorem PNT_DAI_of_OZDI (D : PrincipalAHVRMomentData)
    (h : _root_.OZDI.Statement) : PNT_DAI D := by
  intro P hP s hs
  have hzero : P = 0 := relation_zero_of_ozdi h P hP
  subst P
  simp [pGradientMomentCombination, CX01OZDI.gradient]

/-- The previously work-checked conditional forward receiver and the
independent converse compose to an equivalence with the three prior
arithmetic interfaces explicit.  These are not new assumptions. -/
theorem PNT_DAI_iff_OZDI_of_arithmetic (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hSummable : ∀ P : CX01OZDI.Poly,
      LSeriesSummable (pGradientDirichletCoeff P) (2 : ℂ))
    (hRows : FDSNOZDIPrimeLift.PrimeRowsIndependent) :
    PNT_DAI D ↔ _root_.OZDI.Statement :=
  ⟨ozdi_of_PNT_DAI D hReconstruction hSummable hRows, PNT_DAI_of_OZDI D⟩

#check principalMoment_eq_of_gt_one
#check pGradientMomentCombination_eq_of_gt_one
#check PNT_DAI_iff_of_moment_data
#check PNT_DAI_canonical_iff
#check PNT_DAI_of_OZDI
#check PNT_DAI_iff_OZDI_of_arithmetic

#print axioms principalMoment_eq_of_gt_one
#print axioms pGradientMomentCombination_eq_of_gt_one
#print axioms PNT_DAI_iff_of_moment_data
#print axioms PNT_DAI_canonical_iff
#print axioms PNT_DAI_of_OZDI
#print axioms PNT_DAI_iff_OZDI_of_arithmetic

end FDSNOZDITransfer.PreLean.DAI
