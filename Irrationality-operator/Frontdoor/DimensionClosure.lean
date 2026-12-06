import Frontdoor.Definitions
import Frontdoor.DimensionOrder
import Mathlib.Data.ENNReal.Real

/-!
# FRONTDOOR: Hausdorff dimension and strict nesting adapters

Static candidate against Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
No Lean execution has checked this file.

Positive finite critical measure determines the dimension for interior
parameters. Monotonicity then supplies both endpoint dimensions. Strict
nesting follows from inclusion and the distinct dimensions, so an additional
eventual-strict-alphabet asymptotic is not needed for this route.
-/

namespace NumberTheory.Frontdoor

/-- Positive finite critical Hausdorff measure on `(0,1)` and monotonicity
determine the Hausdorff dimensions on the whole closed interval. -/
theorem hausdorffDimension_eq_of_interiorMeasure
    (F : ℝ → Set ℝ)
    (hmono : ∀ s t : ℝ,
      0 ≤ s → s ≤ t → t ≤ 1 → F s ⊆ F t)
    (hmeasure : ∀ s : ℝ, 0 < s → s < 1 →
      0 < MeasureTheory.Measure.hausdorffMeasure s (F s) ∧
      MeasureTheory.Measure.hausdorffMeasure s (F s) < ⊤) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      dimH (F s) = ENNReal.ofReal s := by
  let d : ℝ → ℝ := fun s => (dimH (F s)).toReal
  have hfinite : ∀ s : ℝ, dimH (F s) ≠ ⊤ :=
    fun s => Real.dimH_ne_top (F s)
  have hdmono : ∀ s t : ℝ,
      0 ≤ s → s ≤ t → t ≤ 1 → d s ≤ d t := by
    intro s t hs hst ht
    exact ENNReal.toReal_mono (hfinite t) (dimH_mono (hmono s t hs hst ht))
  have hdbound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      0 ≤ d s ∧ d s ≤ 1 := by
    intro s _ _
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hdimle : dimH (F s) ≤ (1 : ENNReal) := by
      calc
        dimH (F s) ≤ dimH (Set.univ : Set ℝ) :=
          dimH_mono (Set.subset_univ (F s))
        _ = 1 := Real.dimH_univ
    have hreal := ENNReal.toReal_mono
      (by simp : (1 : ENNReal) ≠ ⊤) hdimle
    simpa only [d, ENNReal.toReal_one] using hreal
  have hdinterior : ∀ s : ℝ, 0 < s → s < 1 → d s = s := by
    intro s hs0 hs1
    let sNN : NNReal := ⟨s, hs0.le⟩
    have hm := hmeasure s hs0 hs1
    have hdim : dimH (F s) = (sNN : ENNReal) :=
      dimH_of_hausdorffMeasure_ne_zero_ne_top
        (d := sNN) (s := F s) hm.1.ne' hm.2.ne
    calc
      d s = (sNN : ENNReal).toReal := congrArg ENNReal.toReal hdim
      _ = (sNN : ℝ) := ENNReal.coe_toReal sNN
      _ = s := rfl
  have hdall := dimension_eq_of_interior d hdmono hdbound hdinterior
  intro s hs0 hs1
  have hreal : (dimH (F s)).toReal = s := hdall s hs0 hs1
  calc
    dimH (F s) = ENNReal.ofReal ((dimH (F s)).toReal) :=
      (ENNReal.ofReal_toReal (hfinite s)).symm
    _ = ENNReal.ofReal s := congrArg ENNReal.ofReal hreal

/-- A nested real family with Hausdorff dimension equal to its parameter
is strictly nested whenever the parameters differ. -/
theorem strictNested_of_dimension
    (F : ℝ → Set ℝ)
    (hmono : ∀ s t : ℝ,
      0 ≤ s → s ≤ t → t ≤ 1 → F s ⊆ F t)
    (hdimension : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      dimH (F s) = ENNReal.ofReal s) :
    ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → F s ⊂ F t := by
  intro s t hs0 hst ht1
  have hs1 : s ≤ 1 := hst.le.trans ht1
  have ht0 : 0 ≤ t := hs0.trans hst.le
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨hmono s t hs0 hst.le ht1, ?_⟩
  intro heq
  have he : ENNReal.ofReal s = ENNReal.ofReal t := by
    calc
      ENNReal.ofReal s = dimH (F s) := (hdimension s hs0 hs1).symm
      _ = dimH (F t) := congrArg dimH heq
      _ = ENNReal.ofReal t := hdimension t ht0 ht1
  have hst_eq : s = t := by
    simpa only [ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal ht0]
      using congrArg ENNReal.toReal he
  exact hst.ne hst_eq

end NumberTheory.Frontdoor
