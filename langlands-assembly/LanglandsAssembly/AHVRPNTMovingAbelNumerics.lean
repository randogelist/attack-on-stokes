import LanglandsAssembly.AHVRPNTThreeAnalyticGRHTarget

set_option autoImplicit false
noncomputable section

open Filter

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelNumerics

open AHVRPNTSharpCutoff
open AHVRPNTThreeAnalyticGRHTarget

/-!
# Moving-Abel numerical contraction closure

The moving-width Abel estimate has two conceptually different pieces.

The arithmetic partial-summation step naturally produces a prefix term with
coefficient

  width X / (ε - width X).

The published MovingAbelControl asks for the uniform contraction 1/3.
Since width X tends to zero, the coefficient is eventually at most 1/3 for
every fixed positive ε. This module proves that numerical conversion and
isolates the remaining arithmetic step in RawMovingAbelControl.

No reconstruction, RH, GRH, PLSI, HVR, or Ramanujan proposition is used.
-/

/-- The sharp response width tends to zero. -/
theorem width_tendsto_zero :
    Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- The sharp response width is pointwise nonnegative. -/
theorem width_nonneg (X : ℕ) :
    0 ≤ width X :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- For every positive exponent, the natural Abel prefix coefficient is
eventually a strict contraction by one third. -/
theorem eventually_width_ratio_le_one_third
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      width X < ε ∧
      width X / (ε - width X) ≤ (1 : ℝ) / 3 := by
  have hquarter : 0 < ε / 4 := by linarith
  have hev : ∀ᶠ X : ℕ in atTop, width X < ε / 4 :=
    width_tendsto_zero.eventually (Iio_mem_nhds hquarter)
  filter_upwards [hev] with X hX
  have hw := width_nonneg X
  have hlt : width X < ε := by linarith
  have hden : 0 < ε - width X := by linarith
  refine ⟨hlt, ?_⟩
  rw [div_le_iff₀ hden]
  nlinarith

/--
Raw arithmetic moving-Abel interface before replacing the natural shrinking
coefficient by the fixed one-third contraction.

This is strictly closer to the finite partial-summation identity than the
public MovingAbelControl: the numerical contraction is not stored here.
-/
structure RawMovingAbelControl {q : ℕ}
    (χ : DirichletCharacter ℂ q) : Prop where
  estimate :
    ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
        ∀ X : ℕ, N ≤ X → ∀ M : ℝ, 0 ≤ M →
          (∀ m : ℕ, m ≤ X →
            scaledBoundaryNorm χ T ε m ≤ M) →
          width X < ε →
          scaledBoundaryNorm χ T ε X ≤
            A * localL1 (approxResponse χ X) T + D +
              (width X / (ε - width X)) * M

/-- The raw arithmetic inequality canonically produces the public moving-Abel
control. The only extra step is the theoremic width-ratio contraction. -/
def movingAbelControlOfRaw
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (R : RawMovingAbelControl χ) :
    MovingAbelControl χ where
  estimate := by
    intro T hT ε hε
    obtain ⟨N₀, A, D, hA, hD, hraw⟩ :=
      R.estimate T hT ε hε
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.1 (eventually_width_ratio_le_one_third ε hε)
    refine ⟨max N₀ N₁, A, D, hA, hD, ?_⟩
    intro X hX M hM hp
    have hX₀ : N₀ ≤ X := le_trans (le_max_left _ _) hX
    have hX₁ : N₁ ≤ X := le_trans (le_max_right _ _) hX
    have hratio := (hN₁ X hX₁).2
    have hwidth := (hN₁ X hX₁).1
    have hbase := hraw X hX₀ M hM hp hwidth
    have hmul0 :
        (width X / (ε - width X)) * M ≤ ((1 : ℝ) / 3) * M :=
      mul_le_mul_of_nonneg_right hratio hM
    have hmul :
        (width X / (ε - width X)) * M ≤ M / 3 := by
      calc
        _ ≤ ((1 : ℝ) / 3) * M := hmul0
        _ = M / 3 := by ring
    exact hbase.trans
      (add_le_add_left hmul (A * localL1 (approxResponse χ X) T + D))

/-- Family-wide raw arithmetic target. -/
def RawMovingAbelTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → RawMovingAbelControl χ

/-- Closing the raw arithmetic target closes the original MovingAbel target. -/
theorem MOVING_ABEL_TARGET_OF_RAW :
    RawMovingAbelTarget →
      AHVRPNTOnlyAxiomAssembly.MovingAbelTarget := by
  intro h q _ χ hχ
  exact movingAbelControlOfRaw χ (h q χ hχ)

/-- The three-target GRH frontier may replace MovingAbelTarget by the raw
partial-summation target without adding a numerical assumption. -/
def RawThreeAnalyticTargets : Prop :=
  RawMovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.FixedTailTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

theorem THREE_ANALYTIC_TARGETS_OF_RAW
    (h : RawThreeAnalyticTargets) :
    ThreeAnalyticTargets :=
  ⟨MOVING_ABEL_TARGET_OF_RAW h.1, h.2.1, h.2.2⟩

/-- The raw partial-summation formulation is sufficient for the reduced
AHVRPNT primitive-GRH target. -/
theorem AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_RAW_THREE_TARGETS
    (h : RawThreeAnalyticTargets) :
    PoissonLelong.PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_THREE_ANALYTIC
    (threeAnalyticClosureOfTargets (THREE_ANALYTIC_TARGETS_OF_RAW h))

end AHVRPNTMovingAbelNumerics
end LanglandsAssembly
