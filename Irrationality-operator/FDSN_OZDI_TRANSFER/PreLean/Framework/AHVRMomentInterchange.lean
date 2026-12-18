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

/-- Finite Fubini identity for the finite index set P.vars and the
principal moment series. It follows from finite support and summability
of every individual principal moment. Kept separate from the pointwise
algebraic identity so its convergence proof is independently visible. -/
def PGradientFiniteMomentInterchange
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ P : Poly, ∀ s : ℂ, 1 < s.re →
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        D.moment i.2 (s + (2 * i.1 + 3 : ℕ))) =
    ∑' n : ℕ,
      (∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n)

/-- Once the pointwise term identity and finite interchange are proved,
the finite principal-moment combination is exactly the P-gradient
von-Mangoldt Dirichlet transform. -/
theorem pGradientMomentReconstruction_of_finite_interchange
    (D : PrincipalAHVRMomentData)
    (hPointwise : PGradientPointwiseTermIdentity)
    (hInterchange : PGradientFiniteMomentInterchange D) :
    PGradientMomentReconstruction D := by
  intro P s hs
  rw [hInterchange P s hs]
  rw [pGradientVonMangoldtTransform]
  apply tsum_congr
  intro n
  exact hPointwise P s n

#check principalMomentTerm
#check PGradientPointwiseTermIdentity
#check PGradientFiniteMomentInterchange
#check pGradientMomentReconstruction_of_finite_interchange

#print axioms pGradientMomentReconstruction_of_finite_interchange

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
