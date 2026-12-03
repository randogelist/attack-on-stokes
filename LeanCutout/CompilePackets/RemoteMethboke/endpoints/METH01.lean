import MethbokeAddon.WeakFouriermanB.WeakFouriermanB

open Set MeasureTheory SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped ENNReal

#check (MethbokeAddon.WeakFouriermanB.Weak_Fourierman_B :
  ∀ (ν : ℝ), 0 < ν → ∀ (a : Field), SmoothSigmaZero a →
    ∀ (u : Velocity) (p : Pressure) (Tmax : ℝ≥0∞),
      MaximalClassicalFront ν a u p Tmax →
      FourierBudgetFinite (fun t => datumFourierCoeff (u t))
        (min Tmax (ENNReal.ofReal (cutoff (criticalL2Representative a) ν))).toReal →
      Tmax = ⊤ ∧ ∃ (U : Velocity) (P : Pressure), GlobalSmoothNSE ν a U P ∧
        ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tmax → U t = u t ∧ P t = p t)

#print axioms MethbokeAddon.WeakFouriermanB.Weak_Fourierman_B
