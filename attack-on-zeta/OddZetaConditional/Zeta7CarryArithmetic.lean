import OddZetaConditional.Zeta7PrimeCarry
import OddZetaConditional.Zeta7ResidueWitness
import OddZetaConditional.Zeta7CarryWindow

/-!
# Integration target for exact carry arithmetic

The prime bridge, denominator-scaled residue extraction, and exact
zero-carry window refer to the same actual rounded Euler sequence.
All cofinal conclusions below retain their arithmetic certificate.

Assigned native work checks are distinct from production dual admission.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7CarryArithmetic

open Zeta7EulerCertificate Zeta7RoundedEuler Zeta7CarryWitness
open Zeta7PrimeCarry Zeta7ResidueWitness

/-- The scaled-modulus test at a prime produces an explicit local witness. -/
theorem primeResidueCheck_gives_witness (p : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hcheck : roundedResidueCheck p (p : ℤ) = true) :
    eulerCheck (p - 1) ((p - 1) * (p - 1)) = true ∨
      eulerCheck p (p * p) = true := by
  apply prime_nondivisibility_gives_witness p hp hp3
  intro hdiv
  have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  exact ((roundedResidueCheck_iff p (p : ℤ) hpZ).1 hcheck)
    (Int.dvd_iff_emod_eq_zero.mp hdiv)

/-- OPEN sufficient arithmetic certificate expressed as an executable check. -/
def CofinalPrimeResidueCertificate : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
    roundedResidueCheck p (p : ℤ) = true

theorem cofinalPrimeResidue_iff_primeCarry :
    CofinalPrimeResidueCertificate ↔ CofinalPrimeCarryCertificate := by
  constructor
  · intro h N
    obtain ⟨p, hNp, hp, hc⟩ := h N
    have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    refine ⟨p, hNp, hp, ?_⟩
    intro hd
    exact ((roundedResidueCheck_iff p (p : ℤ) hpZ).1 hc)
      (Int.dvd_iff_emod_eq_zero.mp hd)
  · intro h N
    obtain ⟨p, hNp, hp, hd⟩ := h N
    have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    refine ⟨p, hNp, hp, (roundedResidueCheck_iff p (p : ℤ) hpZ).2 ?_⟩
    exact fun hz => hd (Int.dvd_iff_emod_eq_zero.mpr hz)

theorem ZETA7_IRRATIONAL_OF_COFINAL_PRIME_RESIDUES
    (C : CofinalPrimeResidueCertificate) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_PRIME_CARRY
    (cofinalPrimeResidue_iff_primeCarry.1 C)

end AttackOnZeta.Zeta7CarryArithmetic
