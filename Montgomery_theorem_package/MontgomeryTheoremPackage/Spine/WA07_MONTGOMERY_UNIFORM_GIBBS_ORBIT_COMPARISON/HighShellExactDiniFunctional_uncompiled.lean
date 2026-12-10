import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthDini_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Canonical fourth-root positive-part cost of one centered pair-sum shell.

Negative connected energy is favorable and costs zero.
-/
def upperCenteredPairDiniCost (Y shell : ℕ) : ℝ :=
  Real.sqrt
    (Real.sqrt
      (max 0
        ((1 + upperShellHeight Y shell) *
          upperFourthCenteredPairSumEnergy Y shell)))

/-- The canonical Dini cost is nonnegative. -/
theorem upperCenteredPairDiniCost_nonneg (Y shell : ℕ) :
    0 ≤ upperCenteredPairDiniCost Y shell := by
  unfold upperCenteredPairDiniCost
  positivity

/-- Fourth power of the canonical cost recovers the positive pair energy. -/
theorem upperCenteredPairDiniCost_pow_four (Y shell : ℕ) :
    (upperCenteredPairDiniCost Y shell) ^ 4 =
      max 0
        ((1 + upperShellHeight Y shell) *
          upperFourthCenteredPairSumEnergy Y shell) := by
  let x :=
    max 0
      ((1 + upperShellHeight Y shell) *
        upperFourthCenteredPairSumEnergy Y shell)
  have hx : 0 ≤ x := by dsimp [x]; exact le_max_left _ _
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  unfold upperCenteredPairDiniCost
  change (Real.sqrt (Real.sqrt x)) ^ 4 = x
  rw [show (Real.sqrt (Real.sqrt x)) ^ 4 =
      ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 by ring]
  rw [Real.sq_sqrt hsx, Real.sq_sqrt hx]

/--
Exact envelope-free upper research law.

The sum runs only through the first inactive dyadic shell.  It asks directly
that the positive connected pair-energy fourth-root budget be negligible
relative to the raw Montgomery low-zero scale (log H)^2.
-/
def CriticalHighShellExactPairDiniLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y J : ℕ,
      N ≤ Y →
      (∀ shell : ℕ, shell < J → upperFourthActive Y shell) →
      ¬ upperFourthActive Y J →
      (∑ shell ∈ Finset.range J,
        upperCenteredPairDiniCost Y shell) ≤
          ε * upperDiniNormalization Y

/--
The existential-envelope law and the exact positive-part law are intended to
be equivalent.

Forward:
  energy <= b^4/(1+h) with b>=0
  implies canonicalCost <= b.

Reverse:
  choose b=canonicalCost;
  negative energy is free and positive energy is reproduced exactly.

This is finite real-order algebra and introduces no analytical input.
-/
def ExactPairDiniIffEnvelopeDini : Prop :=
  CriticalHighShellExactPairDiniLaw ↔
    CriticalHighShellCenteredPairSumDiniLaw

/--
Research-level semantic name for the upper WA07 manifestation.
-/
abbrev WA07UpperExactDiniResearch : Prop :=
  CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
