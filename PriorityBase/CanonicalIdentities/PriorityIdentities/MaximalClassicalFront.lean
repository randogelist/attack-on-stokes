import MethbokeAddon.WeakFouriermanB.WeakFouriermanB

open Set MeasureTheory SingularClosure QuasiFeffermanB
open scoped ENNReal

namespace MethbokeAddon.WeakFouriermanB

example
    (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a) :
    ∃ Tmax : ℝ≥0∞, ∃ (u : Velocity) (p : Pressure),
      MaximalClassicalFront ν a u p Tmax :=
  smooth_datum_maximal_classical_front_exists ν hν a ha

end MethbokeAddon.WeakFouriermanB

#print axioms MethbokeAddon.WeakFouriermanB.smooth_datum_maximal_classical_front_exists
