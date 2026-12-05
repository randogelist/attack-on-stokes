import LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIBalancedMomentAmplification

open PoissonLelongTopLevel
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness

/-!
# Unconditional local balanced-moment amplification

The local amplification interface from the balanced-moment module is elementary.
At power one the balanced mass has the exact sum-of-squares decomposition

`M_1 = 2 * rank + sum_j (|alpha_j| - |alpha_j|⁻¹)^2`.

A positive normalized radial displacement means that the corresponding radius
is not one, so one square is strictly positive.  Thus power one already exceeds
the Ramanujan baseline; no cofinal limiting argument is required locally.
-/

/-- The nonnegative sum-of-squares defect of the local Satake radii. -/
def satakeBalancedEnergy (S : SatakeDatum) : ℝ :=
  ∑ j : Fin S.rank, (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2

/-- Balanced energy is nonnegative. -/
theorem SATAKE_BALANCED_ENERGY_NONNEG (S : SatakeDatum) :
    0 ≤ satakeBalancedEnergy S := by
  classical
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- Exact power-one decomposition of balanced mass into baseline plus squares. -/
theorem SATAKE_BALANCED_POWER_MASS_ONE_IDENTITY (S : SatakeDatum) :
    satakeBalancedPowerMass S 1 =
      2 * (S.rank : ℝ) + satakeBalancedEnergy S := by
  classical
  unfold satakeBalancedPowerMass satakeBalancedEnergy
  simp only [mul_one]
  calc
    (∑ j : Fin S.rank,
        (‖S.alpha j‖ ^ 2 + (‖S.alpha j‖⁻¹) ^ 2)) =
      ∑ j : Fin S.rank,
        (2 + (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          have hrpos : 0 < ‖S.alpha j‖ :=
            norm_pos_iff.mpr (S.alpha_ne_zero j)
          have hrne : ‖S.alpha j‖ ≠ 0 := ne_of_gt hrpos
          have hmul : ‖S.alpha j‖ * ‖S.alpha j‖⁻¹ = 1 :=
            mul_inv_cancel₀ hrne
          nlinarith
    _ = (∑ _j : Fin S.rank, (2 : ℝ)) +
        ∑ j : Fin S.rank, (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2 := by
          rw [Finset.sum_add_distrib]
    _ = 2 * (S.rank : ℝ) +
        ∑ j : Fin S.rank, (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2 := by
          simp [mul_comm]

/-- Positive radial displacement forces positive balanced energy. -/
theorem SATAKE_BALANCED_ENERGY_POS_OF_RADIAL_DISPLACEMENT
    (S : SatakeDatum) (j : Fin S.rank)
    (hRadial : 0 < satakeRadialDisplacement S j) :
    0 < satakeBalancedEnergy S := by
  classical
  have hlogne : Real.log ‖S.alpha j‖ ≠ 0 := by
    intro hzero
    have hz : satakeRadialDisplacement S j = 0 := by
      simp [satakeRadialDisplacement, hzero]
    linarith
  have hrneone : ‖S.alpha j‖ ≠ 1 := by
    intro hone
    apply hlogne
    simp [hone]
  have hrpos : 0 < ‖S.alpha j‖ :=
    norm_pos_iff.mpr (S.alpha_ne_zero j)
  have hrne : ‖S.alpha j‖ ≠ 0 := ne_of_gt hrpos
  have hdiffne : ‖S.alpha j‖ - ‖S.alpha j‖⁻¹ ≠ 0 := by
    intro hzero
    have heq : ‖S.alpha j‖ = ‖S.alpha j‖⁻¹ :=
      sub_eq_zero.mp hzero
    have hsq : ‖S.alpha j‖ * ‖S.alpha j‖ = 1 := by
      calc
        ‖S.alpha j‖ * ‖S.alpha j‖ =
            ‖S.alpha j‖⁻¹ * ‖S.alpha j‖ :=
          congrArg (fun x : ℝ => x * ‖S.alpha j‖) heq
        _ = 1 := inv_mul_cancel₀ hrne
    have hone : ‖S.alpha j‖ = 1 := by
      nlinarith
    exact hrneone hone
  have hterm : 0 < (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2 :=
    sq_pos_of_ne_zero hdiffne
  have hle :
      (‖S.alpha j‖ - ‖S.alpha j‖⁻¹) ^ 2 ≤
        satakeBalancedEnergy S := by
    unfold satakeBalancedEnergy
    exact Finset.single_le_sum
      (fun i _ => sq_nonneg (‖S.alpha i‖ - ‖S.alpha i‖⁻¹))
      (Finset.mem_univ j)
  exact lt_of_lt_of_le hterm hle

/-- The local amplification interface is inhabited canonically, with power one. -/
def radialToBalancedMomentAmplification
    {V : Type} (S : V → SatakeDatum) :
    RadialToBalancedMomentAmplification S where
  amplify := by
    intro v j hRadial
    refine ⟨1, ?_⟩
    rw [SATAKE_BALANCED_POWER_MASS_ONE_IDENTITY]
    have hEnergy :=
      SATAKE_BALANCED_ENERGY_POS_OF_RADIAL_DISPLACEMENT (S v) j hRadial
    linarith

/-- Consequently radial completeness alone yields balanced-moment completeness. -/
def balancedMomentCompletenessOfRadialCompleteness
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S) :
    SatakeBalancedMomentCompleteness F S :=
  SoftATierExactPLSIBalancedMomentCompleteness.
    balancedMomentCompletenessOfRadialCompleteness
      F S C (radialToBalancedMomentAmplification S)

/-- The radial frontier therefore factors unconditionally through the positive
balanced-moment frontier. -/
theorem RADIAL_COMPLETENESS_TO_BALANCED_MOMENT_COMPLETENESS
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) :
    SatakeRadialCompleteness F S →
      SatakeBalancedMomentCompleteness F S :=
  balancedMomentCompletenessOfRadialCompleteness F S

end SoftATierExactPLSIBalancedMomentAmplification
end LanglandsAssembly
