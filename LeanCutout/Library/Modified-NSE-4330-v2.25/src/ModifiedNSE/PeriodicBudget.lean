import ModifiedNSE.Periodic
import ModifiedNSE.Integrated

/-! Integrated Serrin action of the ordinary periodic cutoff coefficients. -/

set_option autoImplicit false
namespace ModifiedNSE.Periodic
noncomputable section
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {ν : ℝ} {a : Physical.Field d} {u : Physical.Velocity d} {p : Pressure d}
  {τ : ℝ≥0∞}

theorem cutoffSquare_aemeasurable {b : Coeff d} (g : PeriodicGalerkinTower ν b)
    (N : ℕ) (T : ℝ) :
    AEMeasurable (fun t => (cutoffCharge g N t) ^ 2) (volume.restrict (Ico (0 : ℝ) T)) := by
  have h : ContinuousOn (fun t => spectralSquare (unitModes d N) (g.coeff N t)) (Ico 0 T) :=
    (g.spectralSquare_continuousOn N).mono (fun _ ht => ht.1)
  have hc : ContinuousOn (fun t => cutoffCharge g N t) (Ico 0 T) :=
    ENNReal.continuous_ofReal.comp_continuousOn' h
  exact (hc.aemeasurable measurableSet_Ico).pow_const 2

def FiniteAction {b : Coeff d} (g : PeriodicGalerkinTower ν b) : Prop :=
  ∀ n : ℕ, Integrated.budgetLimit (cutoffCharge g) ((n : ℝ) + 1) < ⊤

theorem Estimates.terminal_action (e : Estimates u τ) :
    τ < ⊤ → (∫⁻ t in Ico (0 : ℝ) τ.toReal, (Physical.charge (u t)) ^ 2) = ⊤ := by
  obtain ⟨C, hC, hs⟩ := e.sobolev
  exact Integrated.terminal_of_serrin hC hs e.serrin

theorem budgetLimit_lt_top_iff_before (g : PeriodicGalerkinTower ν (Physical.coeff a))
    (e : Estimates u τ) (approx : Approximation g u τ) (H : ℝ) (hH : 0 ≤ H) :
    Integrated.budgetLimit (cutoffCharge g) H < ⊤ ↔ ENNReal.ofReal H < τ :=
  Integrated.budgetLimit_lt_top_iff_before (comparisonInputs g e approx)
    (fun N => cutoffSquare_aemeasurable g N τ.toReal) e.terminal_action H hH

theorem regular_iff_finiteAction (f : MaximalFront ν a u p τ)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (e : Estimates u τ)
    (approx : Approximation g u τ) : Regular ν a ↔ FiniteAction g :=
  (regular_iff_lifetime_top f).trans
    (Integrated.finite_iff_global (comparisonInputs g e approx)
      (fun N => cutoffSquare_aemeasurable g N τ.toReal) e.terminal_action).symm

end
end ModifiedNSE.Periodic
