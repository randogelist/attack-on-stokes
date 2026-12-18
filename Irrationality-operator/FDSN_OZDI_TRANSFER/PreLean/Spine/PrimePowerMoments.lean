import FDSN_OZDI_TRANSFER.PreLean.AX_main

/-!
# Principal prime-power moment interface for OZDI

This module isolates the arithmetic meaning of the cofinal QQRH branch.
It does not identify an arbitrary moment family with the actual von-Mangoldt
moments: that identification must be supplied by the principal AHVR/
explicit-formula donor.

For a finite polynomial P, the P-gradient moment transform is the finite
sum over P.vars of the evaluated gradient coordinates times the shifted
logarithmic prime-power moments.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.PrimePowerMoments

open FDSNOZDITransfer.PreLean.SelectedAX
open CX01OZDI

/-- Abstract moment family. The intended canonical instance is
M_r(s) = sum_{n>=2} Lambda(n) (log n)^r / n^s, in its convergence region,
continued through the principal completed-zeta/AHVR response. -/
abbrev PrincipalMomentFamily := ℕ → ℂ → ℂ

/-- Finite P-gradient transform of the principal logarithmic prime-power
moments. The shift 2*k+3 matches the odd-zeta derivative coordinates. -/
def gradientMomentTransform
    (M : PrincipalMomentFamily) (p : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ p.vars,
    gradient p i * ((-1 : ℂ) ^ i.2) *
      M i.2 (s + ((2 * i.1 + 3 : ℕ) : ℂ))

/-- The arithmetic output sought from cofinal QQRH: every numerical
polynomial relation annihilates its principal prime-power moment transform. -/
def CofinalQQRHToMomentAnnihilation
    (M : PrincipalMomentFamily) : Prop :=
  ∀ (hRH : ClassicalRH),
    CofinalQQRH →
    FiniteArithmeticAX →
    ∀ p : Poly, Relation p →
      ∀ s : ℂ, gradientMomentTransform M p s = 0

/-- Recovery of prime Dirichlet coefficients from the complete moment
transform. This must use the exact AHVR prime-power/Euler identity and
uniqueness of Dirichlet coefficients, not merely positivity of a measure. -/
def MomentAnnihilationToPrimeCoefficients
    (M : PrincipalMomentFamily) : Prop :=
  ∀ p : Poly, Relation p →
    (∀ s : ℂ, gradientMomentTransform M p s = 0) →
    ∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0

/-- The two analytical/arithmetic interfaces produce the prime-indexed
coefficient control consumed by the P-functional admission spine. -/
theorem cofinalQQRH_primePowerControl_of_moment_bridges
    (M : PrincipalMomentFamily)
    (hCofinalMoment : CofinalQQRHToMomentAnnihilation M)
    (hMomentRecovery : MomentAnnihilationToPrimeCoefficients M) :
    ∀ (hRH : ClassicalRH),
      CofinalQQRH →
      FiniteArithmeticAX →
      ∀ p : Poly, Relation p →
      ∀ q : ℕ, q.Prime →
        coefficient p (q - 1) = 0 := by
  intro hRH hCofinal hAX p hp q hq
  apply hMomentRecovery p hp
  intro s
  exact hCofinalMoment hRH hCofinal hAX p hp s

#check gradientMomentTransform
#check CofinalQQRHToMomentAnnihilation
#check MomentAnnihilationToPrimeCoefficients
#check cofinalQQRH_primePowerControl_of_moment_bridges

#print axioms cofinalQQRH_primePowerControl_of_moment_bridges

end FDSNOZDITransfer.PreLean.PrimePowerMoments
