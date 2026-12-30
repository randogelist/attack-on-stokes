import Mo152672.Spine.S04a_SmoothProductRule
import Mo152672.Spine.S04b_PartialIterSingle

/-!
# S04c — first-order weak product rule

The theorem derives the distributional product identity directly from
the frozen HasWeakPartial definition. Integrability and test-support
conditions are explicit hypotheses so that no implicit local-integrability
or support argument is hidden in the proof.
-/

namespace OMA.S_mo_152672.Spine

open OMA.S_mo_152672
open MeasureTheory
open scoped ContDiff

variable {d : ℕ}
abbrev EucS04c (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- First-order weak product rule for the original weak derivative interface.
The degree and integrability hypotheses are explicit bookkeeping inputs. -/
theorem firstOrderWeakProduct
    {Ω : Set (EucS04c d)}
    {u g χ φ : EucS04c d → ℝ}
    (i : Fin d)
    (hweak : HasWeakPartial Ω u g (Pi.single i 1))
    (hdegree : (∑ j : Fin d, (Pi.single i 1) j) = 1)
    (hχ : ContDiff ℝ ∞ χ)
    (hφ : ContDiff ℝ ∞ φ)
    (hψ : HasCompactSupport (fun x => χ x * φ x))
    (hψinside : tsupport (fun x => χ x * φ x) ⊆ Ω)
    (hA : Integrable (fun x => u x * (partialDeriv i χ x * φ x)))
    (hB : Integrable (fun x => u x * (χ x * partialDeriv i φ x)))
    (hC : Integrable (fun x => g x * (χ x * φ x))) :
    ∫ x, ((partialDeriv i χ x * u x) + χ x * g x) * φ x =
      -∫ x, u x * (χ x * partialDeriv i φ x) := by
  have hweakψ := hweak (fun x => χ x * φ x) (hχ.mul hφ) hψ hψinside
  have hsingle :
      partialIter (Pi.single i 1) (fun x => χ x * φ x) =
        partialDeriv i (fun x => χ x * φ x) :=
    partialIter_single i (fun x => χ x * φ x)
  have hprod := partialDeriv_mul hχ hφ i
  have hderiv :
      partialIter (Pi.single i 1) (fun x => χ x * φ x) =
        fun x => partialDeriv i χ x * φ x + χ x * partialDeriv i φ x := by
    rw [hsingle]
    exact hprod
  have hsplit :
      ∫ x, u x *
          (partialDeriv i χ x * φ x + χ x * partialDeriv i φ x) =
        (∫ x, u x * (partialDeriv i χ x * φ x)) +
          ∫ x, u x * (χ x * partialDeriv i φ x) := by
    have hfun :
        (fun x => u x *
          (partialDeriv i χ x * φ x + χ x * partialDeriv i φ x)) =
        (fun x => u x * (partialDeriv i χ x * φ x) +
          u x * (χ x * partialDeriv i φ x)) := by
      funext x
      ring
    rw [hfun, integral_add hA hB]
  have hweak' :
      (∫ x, g x * (χ x * φ x)) =
        -((∫ x, u x * (partialDeriv i χ x * φ x)) +
          ∫ x, u x * (χ x * partialDeriv i φ x)) := by
    rw [hderiv] at hweakψ
    simpa [hdegree, hsplit] using hweakψ
  have htarget :
      (fun x =>
        ((partialDeriv i χ x * u x) + χ x * g x) * φ x) =
      (fun x =>
        u x * (partialDeriv i χ x * φ x) +
          g x * (χ x * φ x)) := by
    funext x
    ring
  rw [htarget, integral_add hA hC]
  linear_combination hweak'

end OMA.S_mo_152672.Spine
