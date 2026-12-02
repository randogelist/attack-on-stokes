import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace D1Transfer

/-- Scalar spatial probes agreeing almost everywhere agree at every time on a
closed smooth prefix, provided both probes are continuous there. -/
theorem eqOn_closed_prefix_of_ae_eq {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc 0 T)] g)
    (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) :
    EqOn f g (Icc 0 T) :=
  MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hfg hf hg

#print axioms eqOn_closed_prefix_of_ae_eq

end D1Transfer
