import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # D1 time-trace upgrade

A small native interface used by the D1 comparison route. It upgrades almost-everywhere agreement
of continuous scalar probes on a closed positive time interval to pointwise agreement on that
interval. The later assembly from all scalar probes to equality of selected velocity representatives
and a full native solution contract remains a separate obligation.

This source was migrated from the worked-through `parallel-bridge-workflow` research package.
No current native-worker compilation or certification is asserted by the migration.
-/

open MeasureTheory Set

namespace D1Transfer

/-- Scalar probes agreeing almost everywhere agree at every time on a closed
positive prefix, provided both probes are continuous there. -/
theorem eqOn_closed_prefix_of_ae_eq {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc 0 T)] g)
    (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) :
    EqOn f g (Icc 0 T) :=
  MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hfg hf hg

#print axioms eqOn_closed_prefix_of_ae_eq

end D1Transfer
