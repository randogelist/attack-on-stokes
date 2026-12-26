import Spine.HalfRational
import Spine.HalfSector

/-! Isolate the open estimate for finite cosine vectors. It suffices to
control the upper tails of shifted squares at rational mass fractions. -/

namespace SteklovOdd

open Set MeasureTheory

def InteriorHalfEstimate : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ → ℝ, HalfWeight w t → HalfEstimate w t

theorem interiorHalfEstimate_of_rational (h : RationalExcessBound) : InteriorHalfEstimate :=
  fun _ ht _ hw => halfEstimate_of_rational h ht hw

theorem mirrorInequality_of_interiorHalfEstimate (h : InteriorHalfEstimate)
    {Γ : Set ℝ} (hm : MeasurableSet Γ) : MirrorInequality Γ :=
  mirrorInequality_of_halfEstimate hm (fun _ _ _ _ _ ht hw => h _ ht _ hw)

theorem mirrorInequality_of_rational (h : RationalExcessBound)
    {Γ : Set ℝ} (hm : MeasurableSet Γ) : MirrorInequality Γ :=
  mirrorInequality_of_interiorHalfEstimate (interiorHalfEstimate_of_rational h) hm

#print axioms mirrorInequality_of_rational

end SteklovOdd
