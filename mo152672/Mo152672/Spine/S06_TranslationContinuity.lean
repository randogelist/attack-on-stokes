import Mo152672.Spine.S00_NativeAnchors
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# S06 — strong continuity of Euclidean translations in finite Lp

This module turns the native measure-preserving-composition theorem into
the exact translation-orbit continuity statement used by the approximate
identity estimate.
-/

namespace OMA.S_mo_152672.Spine

open MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Translation as a continuous self-map. -/
def euclideanTranslationMap (a : Euc d) : C(Euc d, Euc d) :=
  ⟨fun x => x + a, continuous_id.add continuous_const⟩

/-- The parameter-to-translation-map assignment is continuous. -/
theorem euclideanTranslationMap_continuous :
    Continuous (euclideanTranslationMap (d := d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.add continuous_fst

/-- The Lp translation orbit, represented by composition with x ↦ x+a. -/
noncomputable def lpTranslate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Euc d) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Lp ℝ p (volume : Measure (Euc d)) :=
  Lp.compMeasurePreserving (euclideanTranslationMap a)
    (measurePreserving_add_right (volume : Measure (Euc d)) a) f

/-- Translation by zero acts as the identity on Lp. -/
theorem lpTranslate_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure (Euc d))) :
    lpTranslate (d := d) (0 : Euc d) f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_add_right (volume : Measure (Euc d)) (0 : Euc d))] with x hx
  simpa [lpTranslate, euclideanTranslationMap] using hx

/-- Finite-exponent Lp translations depend continuously on the translation vector. -/
theorem lpTranslate_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Continuous (fun a : Euc d => lpTranslate (d := d) a f) := by
  change Continuous (fun a : Euc d =>
    Lp.compMeasurePreserving (euclideanTranslationMap a)
      (measurePreserving_add_right (volume : Measure (Euc d)) a) f)
  exact continuous_const.compMeasurePreservingLp
    (euclideanTranslationMap_continuous (d := d))
    (fun a => measurePreserving_add_right (volume : Measure (Euc d)) a) hp

/-- In particular, translations converge strongly to the identity at zero. -/
theorem lpTranslate_tendsto_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp ℝ p (volume : Measure (Euc d))) :
    Filter.Tendsto (fun a : Euc d => lpTranslate (d := d) a f)
      (nhds 0) (nhds f) := by
  have hzero := lpTranslate_zero (d := d) (p := p) f
  conv_rhs => rw [← hzero]
  exact (lpTranslate_continuous (d := d) hp f).continuousAt
    (x := (0 : Euc d))

end OMA.S_mo_152672.Spine
