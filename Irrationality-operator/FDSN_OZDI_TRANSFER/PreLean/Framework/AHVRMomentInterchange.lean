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
open FDSNOZDIPrimeLift

/-- The nth L-series summand of the principal logarithmic moment. -/
def principalMomentTerm (r : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term
    (fun j => Complex.log (j : ℂ) ^ r *
      (ArithmeticFunction.vonMangoldt j : ℂ)) s n

/-- The ordinary single-coordinate P-gradient Dirichlet coefficient,
including its von-Mangoldt weight. -/
def pGradientRowFunction (P : Poly) (i : Index) : ℕ → ℂ :=
  fun j =>
    (ArithmeticFunction.vonMangoldt j : ℂ) *
      (gradient P i *
        (((-Real.log ((j : ℝ) + 1)) ^ i.2 : ℝ) : ℂ) /
        (((j : ℂ) + 1) ^ (2 * i.1 + 3)))

/-- Single-row term identity. This is the only place where the complex
logarithm, real logarithm, sign and cpow shift have to be reconciled. -/
def PGradientSingleRowTermIdentity : Prop :=
  ∀ (P : Poly) (i : Index) (s : ℂ) (n : ℕ),
    gradient P i * ((-1 : ℂ) ^ i.2) *
      principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n =
    LSeries.term (pGradientRowFunction P i) s n

/-- Predecessor-index coefficient identity. At j>0 it is the definition
of coefficient after rewriting (j-1)+1=j. At j=0 the von-Mangoldt
factor vanishes. -/
def PGradientPredecessorCoefficientIdentity : Prop :=
  ∀ (P : Poly) (j : ℕ),
    (∑ i ∈ P.vars, pGradientRowFunction P i j) =
      (ArithmeticFunction.vonMangoldt j : ℂ) * coefficient P (j - 1)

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
        exact hPred P j

/-- The only Fubini obligation: move a finite sum over P.vars through
the principal moment series. It is justified from finite support and
absolute summability of the individual AHVR moments. -/
def PGradientFiniteMomentFubini : Prop :=
  ∀ P : Poly, ∀ s : ℂ, 1 < s.re →
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        (∑' n : ℕ, principalMomentTerm i.2
          (s + (2 * i.1 + 3 : ℕ)) n)) =
    ∑' n : ℕ,
      (∑ i ∈ P.vars,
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
    have hnonneg : 0 ≤ ((2 * i.1 + 3 : ℕ) : ℂ).re := by positivity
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
    rfl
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
  rw [hInterchange P s hs]
  rw [pGradientVonMangoldtTransform]
  apply tsum_congr
  intro n
  exact hPointwise P s n

#check principalMomentTerm
#check pGradientRowFunction
#check PGradientSingleRowTermIdentity
#check PGradientPredecessorCoefficientIdentity
#check pointwiseIdentity_of_rowIdentities
#check PGradientFiniteMomentFubini
#check finiteMomentInterchange_of_fubini
#check PGradientFiniteMomentInterchange
#check pGradientMomentReconstruction_of_finite_interchange

#print axioms pointwiseIdentity_of_rowIdentities
#print axioms pGradientMomentReconstruction_of_finite_interchange

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
