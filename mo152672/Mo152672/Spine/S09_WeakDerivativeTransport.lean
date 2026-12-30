import Mo152672.Spine.S08_ConvolutionSmoothness
import Mo152672.Main

/-!
# S09 — global weak derivative transport contract

For a globally localized weak derivative, test against the translated
reflected mollifier kernel. The sign from the weak identity cancels the
sign from differentiating x ↦ ρ(x-z) in z. This module records the exact
pointwise transport goal; it does not assert it without the kernel
differentiation and integral-commutation proof.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped Convolution ContDiff

variable {d : ℕ}
abbrev EucS09 (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Global distributional weak derivative, with no domain restriction on tests. -/
def GlobalWeakPartial (u g : EucS09 d → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ φ : EucS09 d → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, g x * φ x =
        (-1 : ℝ) ^ (∑ i : Fin d, α i) *
          ∫ x, u x * partialIter α φ x

/-- Pointwise derivative-transport identity for convolution by a smooth
compactly supported kernel. The derivative is the original ordered
partialIter; no permutation convention is silently substituted. -/
def ConvolutionTransportGoal
    (u g ρ : EucS09 d → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ x,
    partialIter α
      (fun y => ∫ z, u z * ρ (y - z)) x =
        ∫ z, g z * ρ (x - z)

/-- The exact implication needed by S09 after global weak localization. -/
def WeakConvolutionTransportGoal
    (u g ρ : EucS09 d → ℝ) (α : Fin d → ℕ) : Prop :=
  GlobalWeakPartial u g α → ConvolutionTransportGoal u g ρ α

end OMA.S_mo_152672.Spine
