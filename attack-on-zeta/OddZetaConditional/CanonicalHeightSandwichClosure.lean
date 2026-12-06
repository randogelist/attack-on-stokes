import OddZetaConditional.CanonicalPrimeContentClosure
import OddZetaConditional.OddZetaUniformStructuralClosure

/-!
# Exact height-sandwich closure for CONJECTURE_ZETA_ODD

The canonical integer certificate

  B * Delta < q_previous

is equivalent to inserting any finite natural height H between the two sides:

  B * Delta < H <= q_previous.

This removes prime-factor packet bookkeeping from the logical frontier.  Local
prime-power packets remain useful certificates, but the only load-bearing
finite-place statement is the upper inequality `H <= q_previous`.

No GRH, analytic estimate, research axiom, or irrationality premise is used in
the equivalence below.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.CanonicalHeightSandwichClosure

open UniformAdjacentSaturation

/-- One exact finite height sandwich for adjacent reduced canonical roots. -/
def HeightSandwichCheck
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) : Prop :=
  ∃ H : ℕ,
    (B : ℤ) * crossNumerator r J n < (H : ℤ) ∧
      H ≤ (r J n).den

/-- The height sandwich is exactly the existing reduced cross-check. -/
theorem crossCheck_iff_heightSandwichCheck
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) :
    CrossCheck r B J n ↔ HeightSandwichCheck r B J n := by
  constructor
  · intro h
    exact ⟨(r J n).den, h, le_rfl⟩
  · rintro ⟨H, hsmall, hden⟩
    have hcast : (H : ℤ) ≤ ((r J n).den : ℤ) := by
      exact_mod_cast hden
    exact hsmall.trans_le hcast

/-- Uniform height sandwiches for every intended odd weight and positive
budget. -/
def UniformHeightSandwich : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℕ, 1 ≤ B →
    ∃ J n : ℕ,
      HeightSandwichCheck (OddZetaEulerHankel.hankelRoot k) B J n

/-- Exact A-tier frontier identification of the frozen conjecture. -/
theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH :
    CONJECTURE_ZETA_ODD ↔ UniformHeightSandwich := by
  constructor
  · intro h k hk B hB
    have hcross : CrossAdmission (OddZetaEulerHankel.hankelRoot k) :=
      (ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mp h)
        k hk
    obtain ⟨J, n, hc⟩ := hcross B hB
    exact ⟨J, n,
      (crossCheck_iff_heightSandwichCheck
        (OddZetaEulerHankel.hankelRoot k) B J n).mp hc⟩
  · intro h
    apply
      ConjectureZetaOddConsequences.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CROSS_ADMISSION.mpr
    intro k hk B hB
    obtain ⟨J, n, hc⟩ := h k hk B hB
    exact ⟨J, n,
      (crossCheck_iff_heightSandwichCheck
        (OddZetaEulerHankel.hankelRoot k) B J n).mpr hc⟩

/-- The exact finite sandwiches feed the already constructed uniform analytic
receiver for the actual odd zeta values. -/
theorem ALL_ODD_ZETA_IRRATIONAL_OF_UNIFORM_HEIGHT_SANDWICH
    (h : UniformHeightSandwich) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) :=
  AttackOnZeta.CONJECTURE_ZETA_ODD_IMPLIES_ALL_ODD_ZETA_IRRATIONAL
    (CONJECTURE_ZETA_ODD_IFF_UNIFORM_HEIGHT_SANDWICH.mpr h)

end AttackOnZeta.CanonicalHeightSandwichClosure
