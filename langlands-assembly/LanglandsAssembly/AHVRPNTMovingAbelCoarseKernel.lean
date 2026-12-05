import LanglandsAssembly.AHVRPNTMovingAbelNumerics

set_option autoImplicit false
noncomputable section

open Filter

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelCoarseKernel

open AHVRPNTSharpCutoff
open AHVRPNTMovingAbelNumerics
open AHVRPNTThreeAnalyticGRHTarget

/-!
# Coarse moving-Abel contraction kernel

The exact raw target used the coefficient

  width X / (epsilon - width X).

A direct continuous Abel estimate with the discrete prefix norm naturally uses

  (floor u + 1)^epsilon <= (u + 1)^epsilon <= 2^epsilon * u^epsilon

for u >= 1.  Thus the arithmetic proof naturally produces the weaker
coefficient

  2^epsilon * width X / (epsilon - width X).

Nothing is lost for the GRH route: width X tends to zero, so this coarser
coefficient is still eventually at most one third.

This module therefore weakens the remaining arithmetic moving-Abel obligation
to the form directly suggested by the corrected continuous-boundary formula.
No inhabitant of the coarse arithmetic target is asserted.
-/

/-- Natural coarse contraction coefficient after replacing floor u + 1 by 2u. -/
def coarseAbelCoefficient (ε : ℝ) (X : ℕ) : ℝ :=
  Real.rpow 2 ε * (width X / (ε - width X))

theorem coarseAbelCoefficient_nonneg
    (ε : ℝ) (X : ℕ) (h : width X < ε) :
    0 ≤ coarseAbelCoefficient ε X := by
  have hR : 0 ≤ Real.rpow 2 ε :=
    Real.rpow_nonneg (by norm_num) _
  have hden : 0 < ε - width X := sub_pos.mpr h
  exact mul_nonneg hR
    (div_nonneg (width_nonneg X) hden.le)

/-- Despite the fixed 2^epsilon loss, the contraction is eventually <= 1/3. -/
theorem eventually_coarseAbelCoefficient_le_one_third
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      width X < ε ∧
      coarseAbelCoefficient ε X ≤ (1 : ℝ) / 3 := by
  let R : ℝ := Real.rpow 2 ε
  have hR : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hden0 : 0 < 3 * R + 1 := by positivity
  have hδ : 0 < ε / (3 * R + 1) := div_pos hε hden0
  have hev : ∀ᶠ X : ℕ in atTop, width X < ε / (3 * R + 1) :=
    width_tendsto_zero.eventually (Iio_mem_nhds hδ)
  filter_upwards [hev] with X hX
  have hw : 0 ≤ width X := width_nonneg X
  have hδlt : ε / (3 * R + 1) ≤ ε := by
    have h1 : 1 ≤ 3 * R + 1 := by linarith
    exact (div_le_iff₀ hden0).2 (by
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h1)])
  have hwidth : width X < ε := hX.trans_le hδlt
  have hden : 0 < ε - width X := sub_pos.mpr hwidth
  refine ⟨hwidth, ?_⟩
  have hmain : (3 * R + 1) * width X < ε :=
    (div_lt_iff₀ hden0).mp hX
  change R * (width X / (ε - width X)) ≤ (1 : ℝ) / 3
  rw [div_le_iff₀ hden]
  nlinarith

/-- Arithmetic moving-Abel interface with the natural floor-loss coefficient. -/
structure CoarseRawMovingAbelControl {q : ℕ}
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
              coarseAbelCoefficient ε X * M

/-- The coarser arithmetic estimate still yields the public moving-Abel target. -/
def movingAbelControlOfCoarseRaw
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (R : CoarseRawMovingAbelControl χ) :
    MovingAbelControl χ where
  estimate := by
    intro T hT ε hε
    obtain ⟨N₀, A, D, hA, hD, hraw⟩ :=
      R.estimate T hT ε hε
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.1
        (eventually_coarseAbelCoefficient_le_one_third ε hε)
    refine ⟨max N₀ N₁, A, D, hA, hD, ?_⟩
    intro X hX M hM hp
    have hX₀ : N₀ ≤ X := le_trans (le_max_left _ _) hX
    have hX₁ : N₁ ≤ X := le_trans (le_max_right _ _) hX
    have hkernel := hN₁ X hX₁
    have hbase := hraw X hX₀ M hM hp hkernel.1
    have hmul :
        coarseAbelCoefficient ε X * M ≤ M / 3 := by
      calc
        coarseAbelCoefficient ε X * M ≤ ((1 : ℝ) / 3) * M :=
          mul_le_mul_of_nonneg_right hkernel.2 hM
        _ = M / 3 := by ring
    exact hbase.trans
      (add_le_add_left hmul
        (A * localL1 (approxResponse χ X) T + D))

/-- Family-wide coarse arithmetic target. -/
def CoarseRawMovingAbelTarget : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CoarseRawMovingAbelControl χ

theorem MOVING_ABEL_TARGET_OF_COARSE_RAW :
    CoarseRawMovingAbelTarget →
      AHVRPNTOnlyAxiomAssembly.MovingAbelTarget := by
  intro h q _ χ hχ
  exact movingAbelControlOfCoarseRaw χ (h q χ hχ)

/-- The compressed right-zero route may use the coarser arithmetic target. -/
def CoarseRawThreeAnalyticTargets : Prop :=
  CoarseRawMovingAbelTarget ∧
  AHVRPNTOnlyAxiomAssembly.FixedTailTarget ∧
  AHVRPNTOnlyAxiomAssembly.HarmonicLiftTarget

theorem THREE_ANALYTIC_TARGETS_OF_COARSE_RAW
    (h : CoarseRawThreeAnalyticTargets) :
    ThreeAnalyticTargets :=
  ⟨MOVING_ABEL_TARGET_OF_COARSE_RAW h.1, h.2.1, h.2.2⟩

end AHVRPNTMovingAbelCoarseKernel
end LanglandsAssembly
