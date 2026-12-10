import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCofinalEntropyGap_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
One diagonal sequence of face parameters.

The three discrete parameters tend to infinity, exact bounded relations are
quarter-phase compatible at each selected height, every nonzero bounded form
has the listed positive gap, and the Chen entropy/localization ratio tends to
zero.
-/
structure FaceCoreEntropyGapSequence where
  slack : ℕ → ℕ
  budget : ℕ → ℕ
  height : ℕ → ℕ
  gap : ℕ → ℝ
  slack_cofinal : Tendsto slack atTop atTop
  budget_cofinal : Tendsto budget atTop atTop
  height_cofinal : Tendsto height atTop atTop
  budget_pos : ∀ n, 1 ≤ budget n
  gap_pos : ∀ n, 0 < gap n
  compatible :
    ∀ n,
      ∀ k : ZetaCriticalZeroUpToHeight
          (faceCoreHeight (height n)) → ℤ,
        FaceCoreModeWithinFixedBudget (budget n) k →
        FaceCoreQuarterCompatible k
  nonzero_gap :
    ∀ n,
      ∀ k : ZetaCriticalZeroUpToHeight
          (faceCoreHeight (height n)) → ℤ,
        FaceCoreModeWithinFixedBudget (budget n) k →
        faceCoreLinearForm (height n) k ≠ 0 →
        gap n ≤ |faceCoreLinearForm (height n) k|
  entropy_ratio_zero :
    Tendsto
      (fun n : ℕ =>
        ((budget n : ℝ) ^
            (criticalZeroCoordinateCount
              (faceCoreHeight (height n)))) /
          (faceBlockY (slack n) (height n) * gap n))
      atTop (𝓝 0)

/-- Sequence-form face research law. -/
def CanonicalFaceCoreEntropyGapSequenceLaw : Prop :=
  Nonempty FaceCoreEntropyGapSequence

/--
A raw diagonal sequence is not by itself enough to inhabit the nested cofinal
law definitionally, because the latter fixes slack and budget before the later
accuracy/height requests.  The monotone sequence form below is the correct
candidate for an equivalent normal form.
-/
def RawSequenceDiagonalizationBoundary : Prop :=
  True

/--
Monotone diagonal sequence form, which is literally sufficient for the nested
cofinal law without reselecting slack/budget after eta and H0.
-/
structure MonotoneFaceCoreEntropyGapSequence
    extends FaceCoreEntropyGapSequence where
  slack_mono : Monotone slack
  budget_mono : Monotone budget

/--
Canonical monotone sequence law.
-/
def CanonicalFaceCoreMonotoneEntropyGapSequenceLaw : Prop :=
  Nonempty MonotoneFaceCoreEntropyGapSequence

/--
The nested cofinal law and the monotone sequence law are intended to be
equivalent by countable diagonal choice.

This remains a finite-choice/order formalization target; it introduces no
number-theory input.
-/
def CofinalEntropyGapIffMonotoneSequence : Prop :=
  CanonicalFaceCoreCofinalEntropyGap ↔
    CanonicalFaceCoreMonotoneEntropyGapSequenceLaw

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
