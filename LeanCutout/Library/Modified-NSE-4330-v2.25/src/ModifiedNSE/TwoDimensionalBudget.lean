import ModifiedNSE.KineticDerivative
import ModifiedNSE.TwoDimensional
import ModifiedNSE.PeriodicBudget

/-! The two-dimensional fourth-power action is controlled by the loss of
squared kinetic energy. The estimate is independent of the horizon and cutoff. -/

set_option autoImplicit false
namespace ModifiedNSE.TwoDimensional
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

/-- Integrating the derivative of E² keeps the sharp coefficient 4ν. -/
theorem energyDissipation_integral_eq {E D : ℝ → ℝ} {ν H : ℝ}
    (hν : 0 < ν) (hH : 0 ≤ H)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt E ((-2 * ν) * D t) (Ici 0) t)
    (hc : ContinuousOn D (Ici 0)) :
    (∫ t in (0 : ℝ)..H, E t * D t) = (E 0 ^ 2 - E H ^ 2) / (4 * ν) := by
  have hE : ContinuousOn E (Icc 0 H) := fun t ht =>
    (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : ContinuousOn D (Icc 0 H) := hc.mono Icc_subset_Ici_self
  have hE2 : ContinuousOn (fun t => E t ^ 2) (Icc 0 H) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).comp_continuousOn' hE
  have hprod : IntervalIntegrable (fun t => E t * D t) volume 0 H :=
    (hE.fun_mul hD).intervalIntegrable_of_Icc hH
  have hder : ∀ t ∈ Ioo (0 : ℝ) H,
      HasDerivAt (fun s => E s ^ 2) ((-4 * ν) * (E t * D t)) t := by
    intro t ht
    have h := ((hd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).fun_pow 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH hE2 hder
    (hprod.const_mul (-4 * ν))
  rw [intervalIntegral.integral_const_mul] at hFTC
  apply (eq_div_iff (ne_of_gt (show 0 < 4 * ν by positivity))).mpr
  linear_combination -hFTC

variable {ν : ℝ} {a : Coeff 2}

theorem cutoff_budget_le_energy_drop (g : PeriodicGalerkinTower ν a) (hν : 0 < ν)
    (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    Integrated.budget (Periodic.cutoffCharge g) H N ≤
      ENNReal.ofReal ((kineticEnergy N a ^ 2 - kineticEnergy N (g.coeff N H) ^ 2) /
        (4 * ν)) := by
  let E := fun t => kineticEnergy N (g.coeff N t)
  let D := fun t => kineticDissipation N (g.coeff N t)
  let Q := fun t => spectralSquare (unitModes 2 N) (g.coeff N t)
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt E ((-2 * ν) * D t) (Ici 0) t :=
    fun t ht => g.kineticEnergy_hasDerivWithinAt N ht
  have hE : ContinuousOn E (Icc 0 H) := fun t ht =>
    (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hD : ContinuousOn D (Icc 0 H) := (g.kineticDissipation_continuousOn N).mono Icc_subset_Ici_self
  have hQ : ContinuousOn Q (Icc 0 H) := (g.spectralSquare_continuousOn N).mono Icc_subset_Ici_self
  have hQ2 : ContinuousOn (fun t => Q t ^ 2) (Icc 0 H) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).comp_continuousOn' hQ
  have hint : IntegrableOn (fun t => Q t ^ 2) (Icc 0 H) := hQ2.integrableOn_Icc
  have hreal : (∫ t in (0 : ℝ)..H, Q t ^ 2) ≤ ∫ t in (0 : ℝ)..H, E t * D t :=
    intervalIntegral.integral_mono_on hH (hQ2.intervalIntegrable_of_Icc hH)
      ((hE.fun_mul hD).intervalIntegrable_of_Icc hH)
      (fun t _ => spectralSquare_sq_le_energy_mul_dissipation N (g.coeff N t))
  have henergy := energyDissipation_integral_eq hν hH hd (g.kineticDissipation_continuousOn N)
  have hzero : E 0 = kineticEnergy N a := g.kineticEnergy_initial_eq N
  rw [henergy, hzero] at hreal
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hreal)
  rw [intervalIntegral.integral_of_le hH, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun t => sq_nonneg (Q t)))]
  unfold Integrated.budget
  apply lintegral_mono
  intro t
  exact (ENNReal.ofReal_pow (spectralSquare_nonneg (unitModes 2 N) (g.coeff N t)) 2).symm.le

/-- A uniform initial kinetic energy bound gives one action bound for all cutoffs,
including the limit inferior. No regularity or approximation witness is used. -/
theorem budgetLimit_le_of_initial_energy (g : PeriodicGalerkinTower ν a) (hν : 0 < ν)
    {B : ℝ} (hB : ∀ N : ℕ, kineticEnergy N a ≤ B) (H : ℝ) (hH : 0 ≤ H) :
    Integrated.budgetLimit (Periodic.cutoffCharge g) H ≤ ENNReal.ofReal (B ^ 2 / (4 * ν)) := by
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro N
  apply (cutoff_budget_le_energy_drop g hν N H hH).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (kineticEnergy_nonneg N a) (hB N) 2)

end
end ModifiedNSE.TwoDimensional
