import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.HeisenbergEhrenfest
import MethbokeAddon.EhrenfestObstruction.Root
import StrongMeasuremanPhysicalFamily
import XRegular.StrongMeasuremanBudget

/-! Node 20 for the native spherical cutoffs and selected global trace on the unit three-torus. -/

open Set SingularClosure AttackOnStokes.XRegular
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

namespace StrongMeasureman.AllDimensions

/-- An infinite native action supremum on a finite slab excludes this original
datum from the selected periodic global trace. -/
theorem torus_heisenbergEhrenfest_obstruction
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (F : MaximalClassicalFront ν a.val u p τ) (H : ℝ) (hH : 0 < H)
    (hpass : (⨆ n, action (torusDensity ν hν a) H n) = ⊤) :
    τ ≤ ENNReal.ofReal H ∧ ¬ Regular3 ν a.val ∧ a ∉ range (PhysicalFamily.trace (hν := hν)) := by
  let M : Model SmoothDatum :=
    ⟨PhysicalFamily.Global hν, PhysicalFamily.trace, {b | Regular3 ν b.val}⟩
  have hs : M.admitted ⊆ M.regular := by
    change range (PhysicalFamily.trace (hν := hν)) ⊆ {b | Regular3 ν b.val}
    rw [PhysicalFamily.range_trace_eq_regular]
  exact heisenbergEhrenfest_obstruction M hs (regular3_iff_lifetime_top ν hν a.val u p τ F).mp
    (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F H hH.le).mpr hpass

/-- The open node 20 conjecture at one viscosity on the unit three-torus. -/
def TorusHeisenbergEhrenfestConjecture (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∃ (a : SmoothDatum) (H : ℝ), 0 < H ∧ (⨆ n, action (torusDensity ν hν a) H n) = ⊤

/-- Node 20 on the unit three-torus, conditional only on a fixed-datum
action witness at positive viscosity. The native maximal front is constructed
from the datum. One such failure rules out universal original-trace admission. -/
theorem T3_HEISENBERG_EHRENFEST_OBSTRUCTION (ν : ℝ) (hν : 0 < ν)
    (hpass : TorusHeisenbergEhrenfestConjecture ν hν) :
    ¬ NSE_B ν ∧ ¬ Function.Surjective (PhysicalFamily.trace (hν := hν)) := by
  obtain ⟨a, H, hH, htop⟩ := hpass
  obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  obtain ⟨_, hirregular, hmissing⟩ := torus_heisenbergEhrenfest_obstruction ν hν a F H hH htop
  exact ⟨fun hall => hirregular (hall a.val a.property), fun hsurj => hmissing (hsurj a)⟩

/-- The historical stopped-drift hypothesis supplies the node 20 action witness
at the reciprocal-clock deadline for the very same periodic datum. -/
theorem torus_action_pass_of_stopped (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {eStar gamma : ℝ} {R : ℕ → ℝ} (hStopped : StoppedForDatum ν hν a eStar gamma R) :
    (⨆ n, action (torusDensity ν hν a) (1 / gamma) n) = ⊤ := by
  have hH : 0 ≤ 1 / gamma := (one_div_pos.mpr hStopped.2.1).le
  obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  by_contra hfinite
  have hbefore := (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F (1 / gamma) hH).mp
    (lt_top_iff_ne_top.mpr hfinite)
  obtain ⟨S, _, hHS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hbefore
  have hlt : 1 / gamma < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH).mp hHS
  exact stopped_forbids_initial_front ν hν a eStar gamma R hStopped S u p
    (F.finite_front S (hH.trans_lt hlt) hSτ) hlt

/-- Failure of universal unforced periodic regularity supplies a node 20 witness.
A positive horizon beyond a finite maximal lifespan has infinite action supremum. -/
theorem torus_conjecture_iff_not_nseB (ν : ℝ) (hν : 0 < ν) :
    TorusHeisenbergEhrenfestConjecture ν hν ↔ ¬ NSE_B ν := by
  constructor
  · intro hpass
    exact (T3_HEISENBERG_EHRENFEST_OBSTRUCTION ν hν hpass).1
  · intro hfail
    classical
    by_contra hnone
    apply hfail
    intro a ha
    let datum : SmoothDatum := ⟨a, ha⟩
    obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a ha
    apply (regular3_iff_lifetime_top ν hν a u p τ F).2
    by_contra hτ
    have hH : 0 < τ.toReal + 1 := by positivity
    have hfin : (⨆ n, action (torusDensity ν hν datum) (τ.toReal + 1) n) ≠ ⊤ :=
      fun htop => hnone ⟨datum, τ.toReal + 1, hH, htop⟩
    have hbefore := (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν datum u p τ F _ hH.le).mp
      (lt_top_iff_ne_top.mpr hfin)
    have hafter : τ < ENNReal.ofReal (τ.toReal + 1) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hτ]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (lt_add_one _)
    exact hbefore.asymm hafter

end StrongMeasureman.AllDimensions
