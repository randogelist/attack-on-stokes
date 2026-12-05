import LanglandsAssembly.AHVRPNTFixedTailMainRange
import LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

open Filter

namespace LanglandsAssembly
namespace AHVRPNTFixedTailFromTwo

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailMainRange

/-!
# Eventual fixed-abscissa tail control

The original FixedAbscissaTailControl quantifies over every natural cutoff,
including X=0. The fixed-abscissa Cauchy theorem only consumes an eventual
tail estimate, so that interface is stronger than necessary.

This module records the exact provider needed by the proof: the same estimate
for starting cutoffs X >= 2. The previously proved main-range capstone
constructs this provider directly.

No initial-cutoff estimate is asserted or needed.
-/

structure FixedAbscissaTailControlFromTwo
    {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop where
  estimate :
    ∀ T b0 b1 C : ℝ,
      0 < T → 0 < b0 → b0 ≤ b1 → 0 ≤ C →
      (∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C) →
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ X Y : ℕ, 2 ≤ X → X ≤ Y →
          ∀ b : ℝ, b0 ≤ b → b ≤ b1 →
            localL1
              (fun t => fixedResponse χ Y b t -
                fixedResponse χ X b t) T
              ≤ A * tailRate b0 X

/-- The main-range theorem constructs the exact eventual tail provider for
every character. -/
def nativeFixedAbscissaTailControlFromTwo
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    FixedAbscissaTailControlFromTwo χ where
  estimate := by
    intro T b0 b1 C hT hb0 hb01 hC hscaled
    refine
      ⟨mainRangeTailCoefficient T b0 b1 C,
        mainRangeTailCoefficient_nonneg
          T b0 b1 C hT hb0 hb01 hC, ?_⟩
    intro X Y hX hXY b hbL hbR
    exact
      FIXED_RESPONSE_LOCAL_L1_TAIL_LE_TAIL_RATE_OF_TWO_LE
        χ T b0 b1 C hT hb0 hb01 hC hscaled
        X Y hX hXY b hbL hbR

/-- Eventual tail control is sufficient for the fixed-abscissa Cauchy property.
The proof simply chooses the Cauchy threshold above both the decay threshold
and the native cutoff 2. -/
theorem SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_FROM_TWO
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P : FixedAbscissaTailControlFromTwo χ)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ := by
  intro T b0 b1 hT hb0 hb1 ε hε
  obtain ⟨C, hC, hc⟩ :=
    h T hT (b0 / 2) (by linarith)
  obtain ⟨A, hA, hest⟩ :=
    P.estimate T b0 b1 C hT hb0 hb1 hC hc
  have ht :
      Tendsto (fun X : ℕ => A * tailRate b0 X)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tailRate_tendsto_zero b0 hb0).const_mul A
  have hev :
      ∀ᶠ X : ℕ in atTop,
        A * tailRate b0 X < ε :=
    ht.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max N 2, ?_⟩
  intro X Y hX hXY b hbL hbR
  have hXN : N ≤ X :=
    le_trans (le_max_left N 2) hX
  have hX2 : 2 ≤ X :=
    le_trans (le_max_right N 2) hX
  exact
    (hest X Y hX2 hXY b hbL hbR).trans
      (le_of_lt (hN X hXN))

/-- Family-wide eventual-tail target; unlike the old FixedTailTarget, this is
already theoremically inhabited. -/
def FixedTailFromTwoTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → FixedAbscissaTailControlFromTwo χ

theorem FIXED_TAIL_FROM_TWO_TARGET_NATIVE :
    FixedTailFromTwoTarget := by
  intro q _ χ hχ
  exact nativeFixedAbscissaTailControlFromTwo χ

end AHVRPNTFixedTailFromTwo
end LanglandsAssembly
