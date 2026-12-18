import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-!
# Finite moment-to-P-gradient interchange

The P-gradient reconstruction is split into two independently auditable
obligations:
1. a pointwise summand identity, carrying the Real.log/Complex.log,
   integer-shift and predecessor-index conversions;
2. finite-sum / tsum interchange, justified by the finite support P.vars
   and absolute convergence of the principal moments.

Neither obligation is identified with relation-sensitive moment
annihilation. This module only reconstructs the arithmetic transform.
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

/-- Pointwise finite-sum identity. This is the exact algebraic adapter
between the shifted moment summands and the coefficient definition.
The n=0 case is discharged by the zero-term convention; for n>0 the proof
uses Real.log_natCast / Complex.log_ofReal, (n-1)+1=n, and cpow_add
on positive natural bases. -/
def PGradientPointwiseTermIdentity : Prop :=
  ∀ P : Poly, ∀ s : ℂ, ∀ n : ℕ,
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) =
    LSeries.term
      (fun j => (ArithmeticFunction.vonMangoldt j : ℂ) *
        coefficient P (j - 1)) s n

/-- The only Fubini obligation: move a finite sum over P.vars through
the principal moment series. This is the standard finite-family tsum
interchange, whose proof uses the individual absolute summability
provided by the AHVR moment theorem. -/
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
#check PGradientPointwiseTermIdentity
#check PGradientFiniteMomentFubini
#check finiteMomentInterchange_of_fubini
#check PGradientFiniteMomentInterchange
#check pGradientMomentReconstruction_of_finite_interchange

#print axioms pGradientMomentReconstruction_of_finite_interchange

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
