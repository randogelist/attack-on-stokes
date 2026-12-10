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
The existential-envelope law and the exact positive-part law are equivalent.
-/
theorem exactPairDini_iff_envelopeDini :
    CriticalHighShellExactPairDiniLaw ↔
      CriticalHighShellCenteredPairSumDiniLaw := by
  constructor
  · intro hExact
    refine ⟨upperCenteredPairDiniCost,
      upperCenteredPairDiniCost_nonneg, ?_, ?_⟩
    · intro Y shell hActive
      let d := 1 + upperShellHeight Y shell
      have hd : 0 < d := by dsimp [d]; positivity
      have hpow := upperCenteredPairDiniCost_pow_four Y shell
      have hraw :
          d * upperFourthCenteredPairSumEnergy Y shell ≤
            (upperCenteredPairDiniCost Y shell) ^ 4 := by
        rw [hpow]
        exact le_max_right _ _
      exact (le_div_iff₀ hd).2 (by
        dsimp [d] at hraw ⊢
        simpa [mul_comm] using hraw)
    · exact hExact
  · rintro ⟨b, hb0, hbEnergy, hbDini⟩
    intro ε hε
    obtain ⟨N, hN⟩ := hbDini ε hε
    refine ⟨N, ?_⟩
    intro Y J hY hActive hTerminal
    have hterm :
        ∀ shell ∈ Finset.range J,
          upperCenteredPairDiniCost Y shell ≤ b Y shell := by
      intro shell hs
      have hsJ : shell < J := Finset.mem_range.mp hs
      have hact := hActive shell hsJ
      have hE := hbEnergy Y shell hact
      let d := 1 + upperShellHeight Y shell
      have hd : 0 < d := by dsimp [d]; positivity
      have hmul :
          d * upperFourthCenteredPairSumEnergy Y shell ≤
            (b Y shell) ^ 4 := by
        exact (le_div_iff₀ hd).1 (by
          dsimp [d] at hE ⊢
          simpa using hE)
      have hmax :
          max 0
              (d * upperFourthCenteredPairSumEnergy Y shell)
            ≤ (b Y shell) ^ 4 := by
        apply max_le
        · positivity
        · exact hmul
      have hcostPow := upperCenteredPairDiniCost_pow_four Y shell
      have hpow :
          (upperCenteredPairDiniCost Y shell) ^ 4 ≤
            (b Y shell) ^ 4 := by
        rw [hcostPow]
        simpa [d] using hmax
      exact
        (pow_le_pow_iff_left₀
          (upperCenteredPairDiniCost_nonneg Y shell)
          (hb0 Y shell) (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
    calc
      (∑ shell ∈ Finset.range J,
          upperCenteredPairDiniCost Y shell)
        ≤ ∑ shell ∈ Finset.range J, b Y shell := by
            exact Finset.sum_le_sum hterm
      _ ≤ ε * upperDiniNormalization Y :=
        hN Y J hY hActive hTerminal

/-- Compatibility proposition name for the proved equivalence. -/
def ExactPairDiniIffEnvelopeDini : Prop :=
  CriticalHighShellExactPairDiniLaw ↔
    CriticalHighShellCenteredPairSumDiniLaw

theorem exactPairDiniIffEnvelopeDini :
    ExactPairDiniIffEnvelopeDini :=
  exactPairDini_iff_envelopeDini

/--
Research-level semantic name for the upper WA07 manifestation.
-/
abbrev WA07UpperExactDiniResearch : Prop :=
  CriticalHighShellExactPairDiniLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
