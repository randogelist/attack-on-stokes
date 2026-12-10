import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreKroneckerLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.RelationLattice_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Linear form of an integer mode on the thin face-core zero carrier. -/
def faceCoreLinearForm
    (H : ℕ)
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : ℝ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
    (k s : ℝ) * s.1.im

/-- Total integer coordinate sum of one core relation vector. -/
def faceCoreCoordinateSum
    {H : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : ℤ :=
  ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H), k s

/--
Quarter-phase compatibility of one exact relation.

The positive face is -pi/2, i.e. -1/4 mod 1 after division by 2*pi.
Thus an exact relation is compatible precisely when its coordinate sum is
divisible by four.
-/
def FaceCoreQuarterCompatible
    {H : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : Prop :=
  faceCoreLinearForm H k = 0 →
    ∃ q : ℤ, faceCoreCoordinateSum k = 4 * q

/--
Any exact relation whose total coordinate sum is zero is automatically
compatible with the quarter-phase target.

In particular, the relation vector attached to an additive pair collision
gamma_1 + gamma_2 = gamma_3 + gamma_4 has coefficient pattern
(+1,+1,-1,-1) and total sum zero.  Hence the face compatibility law cannot
by itself exclude the exact pair collisions appearing in the upper H4 sector.
-/
theorem faceCoreQuarterCompatible_of_coordinateSum_zero
    {H : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ)
    (hsum : faceCoreCoordinateSum k = 0) :
    FaceCoreQuarterCompatible k := by
  intro _hzero
  refine ⟨0, ?_⟩
  simpa [hsum]

/-- Coefficient-budget predicate for the quantitative core Kronecker localizer. -/
def FaceCoreModeWithinBudget
    (η : ℝ) {H : ℕ}
    (k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ) : Prop :=
  ∀ s, Int.natAbs (k s) ≤ faceCoreKroneckerCoefficientBudget η H

/--
Target-compatible localized small-divisor law.

Exact bounded relations are allowed, but only when they respect the quarter
target.  A quantitative gap is required only for genuinely NONZERO linear
forms.  This is strictly weaker than `CanonicalFaceCoreKroneckerLogarithmicLI`.
-/
def CanonicalFaceCoreCompatibleKroneckerLaw : Prop :=
  ∀ slack : ℕ,
    ∀ η : ℝ, 0 < η → η < (1 / 2 : ℝ) →
      ∃ C : ℝ, 0 < C ∧
        ∃ N₀ : ℕ, ∀ H : ℕ, N₀ ≤ H →
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinBudget η k →
            FaceCoreQuarterCompatible k) ∧
          (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
            FaceCoreModeWithinBudget η k →
            faceCoreLinearForm H k ≠ 0 →
            C * Real.exp
                (-(Real.rpow (faceHeight H)
                    (1 + faceELIEpsilon slack))) ≤
              |faceCoreLinearForm H k|)

/--
Extended localized quantitative-Kronecker theorem-port.

This is the target-compatible analogue of `QuantitativeKroneckerFaceCorePort`.
The intended proof groups Fourier modes with identical orbit frequency; target
compatibility makes all coefficients inside an exact-frequency class carry
the same target phase, while the nonzero class differences retain the stated
gap.
-/
def QuantitativeKroneckerFaceCoreCompatiblePort : Prop :=
  ∀ H : ℕ,
    ∀ η gap start : ℝ,
      0 < η →
      η < (1 / 2 : ℝ) →
      0 < gap →
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinBudget η k →
        FaceCoreQuarterCompatible k) →
      (∀ k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ,
        FaceCoreModeWithinBudget η k →
        faceCoreLinearForm H k ≠ 0 →
        gap ≤ |faceCoreLinearForm H k|) →
      ∃ t : ℝ,
        start ≤ t ∧
        t ≤ start + 8 * Real.pi / gap ∧
        FaceCorePositiveBoxHit H t (2 * Real.pi * η)

/-- The stronger exact-relation-free core LI implies the compatible law. -/
theorem coreKroneckerLI_implies_compatibleLaw
    (hLI : CanonicalFaceCoreKroneckerLogarithmicLI) :
    CanonicalFaceCoreCompatibleKroneckerLaw := by
  intro slack η hη hηhalf
  obtain ⟨C, hC, N₀, hgap⟩ := hLI slack η hη hηhalf
  refine ⟨C, hC, N₀, ?_⟩
  intro H hH
  have hbase := hgap H hH
  constructor
  · intro k hk hzero
    by_cases hknz : ∃ s, k s ≠ 0
    · have hpos := hbase k hk hknz
      rw [faceCoreLinearForm, hzero, abs_zero] at hpos
      have hstrict :
          0 < C * Real.exp
            (-(Real.rpow (faceHeight H)
              (1 + faceELIEpsilon slack))) := by
        positivity
      exfalso
      linarith
    · push_neg at hknz
      refine ⟨0, ?_⟩
      unfold faceCoreCoordinateSum
      simp [hknz]
  · intro k hk hnonzero
    have hknz : ∃ s, k s ≠ 0 := by
      by_contra hz
      push_neg at hz
      apply hnonzero
      unfold faceCoreLinearForm
      simp [hz]
    simpa [faceCoreLinearForm] using hbase k hk hknz

/--
Direct face recurrence target from the compatible law.
-/
def CompatibleCoreKroneckerToPositiveFaceRecurrence : Prop :=
  CriticalZeroCountSupport →
  FaceCoreAsymptotics →
  QuantitativeKroneckerFaceCoreCompatiblePort →
  CanonicalFaceCoreCompatibleKroneckerLaw →
    ∀ slack : ℕ,
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ H : ℕ,
          N ≤ H →
          positiveFaceActive H →
          ∃ t ∈ uIoo
              (positiveFaceRequest slack H).left
              (positiveFaceRequest slack H).right,
            (positiveFaceWeightedPacket H).positiveDefect t ≤
              ε * (faceLogScale H) ^ 2

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
