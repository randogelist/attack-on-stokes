import OddZetaConditional.ConjectureZetaOddConsequences
import OddZetaConditional.UniformAdjacentPrimitiveArithmetic

/-!
# Exact prime-content closure for the canonical Euler-Hankel roots

The reduced integer cross-check

  B * Delta < q_previous

is equivalent to the existence of any divisor of the previous reduced
denominator that already dominates `B * Delta`.  A prime-power packet makes
that divisor local: it is a finite product of explicitly prime bases with
positive exponents.

This file proves the finite-place aggregation and the equivalence with
`CONJECTURE_ZETA_ODD`.  It does not construct the prime packets from GRH,
Laguerre estimates, or any other analytic input.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.CanonicalPrimeContentClosure

open UniformAdjacentAdmission UniformAdjacentSaturation
open UniformAdjacentPrimitiveArithmetic

/-- A divisor of the previous reduced denominator already dominates the exact
integer cross-numerator at budget `B`. -/
def GlobalContentCheck
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) : Prop :=
  ∃ Q : ℕ,
    Q ∣ (r J n).den ∧
      (B : ℤ) * crossNumerator r J n < (Q : ℤ)

/-- The global finite-place content check is exactly the existing cross-check. -/
theorem crossCheck_iff_globalContentCheck
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) :
    CrossCheck r B J n ↔ GlobalContentCheck r B J n := by
  constructor
  · intro h
    exact ⟨(r J n).den, dvd_rfl, h⟩
  · rintro ⟨Q, hQ, hsmall⟩
    have hleNat : Q ≤ (r J n).den :=
      Nat.le_of_dvd (r J n).den_pos hQ
    have hleInt : (Q : ℤ) ≤ ((r J n).den : ℤ) := by
      exact_mod_cast hleNat
    exact hsmall.trans_le hleInt

/-- Finite product of local prime powers. -/
def primePowerProduct (S : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  ∏ p ∈ S, p ^ e p

/-- A genuinely prime-by-prime factor of one previous canonical denominator.
The local divisibility fields expose every prime-power contribution; the
product divisibility is retained explicitly so no hidden coprimality lemma is
needed by downstream closure code. -/
structure PrimePowerFactorAt
    (r : ℕ → ℕ → ℚ) (J n H : ℕ) where
  support : Finset ℕ
  exponent : ℕ → ℕ
  support_prime : ∀ p : ℕ, p ∈ support → Nat.Prime p
  exponent_pos : ∀ p : ℕ, p ∈ support → 0 < exponent p
  local_divides :
    ∀ p : ℕ, p ∈ support → p ^ exponent p ∣ (r J n).den
  product_dvd_previous_den :
    primePowerProduct support exponent ∣ (r J n).den
  height_le_product :
    H ≤ primePowerProduct support exponent

/-- An archimedean cross-height together with a finite-place prime-power factor
produces the exact global content check. -/
theorem globalContentCheck_of_height_and_primePowerFactor
    (r : ℕ → ℕ → ℚ) (B J n H : ℕ)
    (hheight : (B : ℤ) * crossNumerator r J n < (H : ℤ))
    (P : PrimePowerFactorAt r J n H) :
    GlobalContentCheck r B J n := by
  refine ⟨primePowerProduct P.support P.exponent,
    P.product_dvd_previous_den, ?_⟩
  have hcast : (H : ℤ) ≤
      (primePowerProduct P.support P.exponent : ℤ) := by
    exact_mod_cast P.height_le_product
  exact hheight.trans_le hcast

/-- Uniform global content surplus for the fixed all-odd canonical family. -/
def UniformGlobalContentSurplus : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∃ J n : ℕ,
      GlobalContentCheck (OddZetaEulerHankel.hankelRoot k) B J n

/-- Exact finite-place reformulation of the frozen conjecture. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_GLOBAL_CONTENT_SURPLUS :
    CONJECTURE_ZETA_ODD ↔ UniformGlobalContentSurplus := by
  constructor
  · intro h k hk B hB
    have hcross : CrossAdmission (OddZetaEulerHankel.hankelRoot k) :=
      (ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mp h)
        k hk
    obtain ⟨J, n, hc⟩ := hcross B hB
    exact ⟨J, n,
      (crossCheck_iff_globalContentCheck
        (OddZetaEulerHankel.hankelRoot k) B J n).mp hc⟩
  · intro h
    apply
      ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mpr
    intro k hk B hB
    obtain ⟨J, n, hc⟩ := h k hk B hB
    exact ⟨J, n,
      (crossCheck_iff_globalContentCheck
        (OddZetaEulerHankel.hankelRoot k) B J n).mpr hc⟩

end AttackOnZeta.CanonicalPrimeContentClosure
