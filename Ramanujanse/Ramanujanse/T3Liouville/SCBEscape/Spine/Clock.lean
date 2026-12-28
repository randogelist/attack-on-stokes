import Ramanujanse.T3Liouville.Spine.Total
import MethbokeAddon.EhrenfestObstruction.DynamicalRoot
import XRegular.StrongMeasuremanBudget

/-! The cutoff actions already escape on the original stopped clock.
The maximal lifetime may equal the clock horizon. -/
noncomputable section
set_option autoImplicit false
open Filter SingularClosure QuasiFeffermanB
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped ENNReal

namespace T3Liouville

variable {ν : ℝ} {hν : 0 < ν} {a : SmoothDatum}
  {eStar gamma : ℝ} {threshold : ℕ → ℝ}

/-- The clock and the initial datum both come from the supplied SCB witness. -/
theorem stopped_lifetime_le_clock
    (hs : StoppedForDatum ν hν a eStar gamma threshold)
    {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (F : MaximalClassicalFront ν a.val u p τ) :
    τ ≤ ENNReal.ofReal (1 / gamma) := by
  have hc : 0 < (1 : ℝ) / gamma := div_pos zero_lt_one hs.2.1
  apply le_of_not_gt
  intro hbefore
  obtain ⟨S, _, hcS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbefore
  have hlt : 1 / gamma < S :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mp hcS
  exact stopped_forbids_initial_front ν hν a eStar gamma threshold hs S u p
    (F.finite_front S (hc.trans hlt) hSτ) hlt

/-- XRegular gives eventual escape past every finite real budget.
The conversion back to a real integral uses finiteness at each cutoff. -/
theorem paid_escape_of_late (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (F : MaximalClassicalFront ν a.val u p τ) {T : ℝ} (hT : 0 ≤ T)
    (hlate : τ ≤ ENNReal.ofReal T) :
    Tendsto (fun n => paid ν hν a n T) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  have he := T3_ACTION_EVENTUALLY_EXCEEDS ν hν a u p τ F T hT hlate
    (ENNReal.ofReal C) ENNReal.ofReal_lt_top
  filter_upwards [he] with n hn
  have hstrict : ENNReal.ofReal C < ENNReal.ofReal (paid ν hν a n T) := by
    rw [ofReal_paid ν hν a n T hT]
    exact hn
  exact le_of_not_gt fun h => (not_le_of_gt hstrict) (ENNReal.ofReal_le_ofReal h.le)

/-- Every fixed horizon at or after the SCB deadline suffices. -/
theorem stopped_paid_escape
    (hs : StoppedForDatum ν hν a eStar gamma threshold)
    {T : ℝ} (hT : 1 / gamma ≤ T) :
    Tendsto (fun n => paid ν hν a n T) atTop atTop := by
  obtain ⟨τ, u, p, F⟩ :=
    smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hc : 0 < (1 : ℝ) / gamma := div_pos zero_lt_one hs.2.1
  exact paid_escape_of_late ν hν a F (hc.le.trans hT)
    ((stopped_lifetime_le_clock hs F).trans (ENNReal.ofReal_le_ofReal hT))

theorem stopped_total_escape
    (hs : StoppedForDatum ν hν a eStar gamma threshold) :
    Tendsto (totalAction ν hν a) atTop atTop := by
  have hc : 0 < (1 : ℝ) / gamma := div_pos zero_lt_one hs.2.1
  exact tendsto_atTop_mono (fun n => paid_le_total ν hν a n (1 / gamma) hc.le)
    (stopped_paid_escape (T := 1 / gamma) hs le_rfl)

end T3Liouville
end
