import FRONTIER_PRIME.Euler.UnitOrbits

/-! The free logarithmic unit action preserves the norm parameter and volume. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField MeasureTheory
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

theorem unitVector_mul (a b : (𝓞 K)ˣ) :
    unitPlaceVector (a * b) = unitPlaceVector a + unitPlaceVector b := by
  have he (w : InfinitePlace K) :
      Real.log (w ((a * b : (𝓞 K)ˣ) : K)) =
        Real.log (w (a : K)) + Real.log (w (b : K)) := by
    rw [NumberField.Units.coe_mul, map_mul, Real.log_mul
      (NumberField.Units.pos_at_place a w).ne' (NumberField.Units.pos_at_place b w).ne']
  unfold unitPlaceVector
  simp_rw [he]
  rfl

def freeLog : Powers K →+ PlaceVector K where
  toFun n := unitPlaceVector (unitProduct K n)
  map_zero' := by
    have hu : unitProduct K 0 = 1 := by simp [unitProduct]
    rw [hu]
    have h := unitVector_mul K 1 1
    rw [one_mul] at h
    exact add_left_cancel (show unitPlaceVector (1 : (𝓞 K)ˣ) + unitPlaceVector (1 : (𝓞 K)ˣ) =
      unitPlaceVector (1 : (𝓞 K)ˣ) + 0 from h.symm.trans (add_zero _).symm)
  map_add' n m := by
    have hu : unitProduct K (n + m) = unitProduct K n * unitProduct K m := by
      simp only [unitProduct, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    rw [hu, unitVector_mul]

def logAction : AddAction (Powers K) (PlaceVector K) where
  vadd n u := freeLog K n + u
  zero_vadd u := by change freeLog K 0 + u = u; rw [map_zero, zero_add]
  add_vadd n m u := by
    change freeLog K (n+m) + u = freeLog K n + (freeLog K m + u)
    rw [map_add, add_assoc]

attribute [local instance] logAction

theorem logAction_apply (n : Powers K) (u : PlaceVector K) :
    n +ᵥ u = unitPlaceVector (unitProduct K n) + u := rfl

theorem logAction_measurable : MeasurableConstVAdd (Powers K) (PlaceVector K) :=
  ⟨fun n => (measurable_const : Measurable (fun _ : PlaceVector K => freeLog K n)).add measurable_id⟩

theorem logAction_invariant : VAddInvariantMeasure (Powers K) (PlaceVector K) volume := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (PlaceVector K)) :=
    Measure.prod.instIsAddHaarMeasure
      (volume : Measure (Fin (InfinitePlace.nrRealPlaces K) → ℝ))
      (volume : Measure (Fin (InfinitePlace.nrComplexPlaces K) → ℝ))
  refine ⟨fun n s hs => ?_⟩
  exact (measurePreserving_add_left (volume : Measure (PlaceVector K))
    (freeLog K n)).measure_preimage hs.nullMeasurableSet

theorem logAction_weight (n : Powers K) (u : PlaceVector K) :
    placeWeight (n +ᵥ u) = placeWeight u := by
  rw [logAction_apply]
  have ha (a b : PlaceVector K) : placeWeight (a+b) = placeWeight a + placeWeight b := by
    simp only [placeWeight, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  rw [ha, unitPlaceVector_weight, zero_add]

end
end FrontierPrime.Expanded.IdealOrbit
