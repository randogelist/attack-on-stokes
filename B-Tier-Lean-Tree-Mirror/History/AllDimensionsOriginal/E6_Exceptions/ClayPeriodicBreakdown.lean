import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.ClayPressure
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.ClayVelocityMean
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.ClayViscosity
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.TorusHeisenbergEhrenfest
import NavierStokes.ComparatorBridge

/-! The E6 witness at a fixed viscosity supplies the initial datum for
Fefferman's periodic breakdown alternative with identically zero force. -/

open Set SingularClosure MethbokeAddon.EhrenfestObstruction
open NavierStokes AttackOnStokes.XRegular MethbokeAddon.WeakFouriermanB
open scoped ContDiff Laplacian

namespace StrongMeasureman.AllDimensions

private theorem comparator_initial (a : SmoothDatum) :
    Comparator.InitialVelocityConditionPeriodic a.val := by
  refine ⟨⟨?_, a.property.smooth⟩, a.property.periodic⟩
  intro x
  rw [← ComparatorBridge.divergence_eq (fun z => a.val z.2) 0 x]
  exact a.property.divergence_free x

private theorem comparator_zero_force :
    Comparator.ForceConditionPeriodic (fun _ : Vec => fun _ : ℝ => (0 : Vec)) := by
  refine ⟨⟨contDiffOn_const⟩, fun _ _ _ _ => rfl, ?_⟩
  intro m K
  refine ⟨0, fun x t ht => ?_⟩
  change ‖iteratedFDerivWithin ℝ m (0 : (Vec × ℝ) → Vec) (univ ×ˢ Ici 0) (x, t)‖ ≤ _
  simp

private theorem comparator_momentum {ν : ℝ} {a : Field} {v : Vec → ℝ → Vec} {p : Vec → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν a (fun _ _ => 0) v p)
    (t : ℝ) (ht : 0 ≤ t) (x : Vec) :
    timeDerivative (fun s y => v y s) t x + convection (fun y => v y t) x +
      SingularClosure.gradient (fun y => p y t) x = ν • laplacian (fun y => v y t) x := by
  have hv := ComparatorBridge.smooth_space_slice
    (ComparatorBridge.fromComparator_smooth h.velocity_smooth) ht
  have hlap : laplacian (fun y => v y t) x = Δ (fun y => v y t) x :=
    ComparatorBridge.laplacian_eq (ComparatorBridge.fromComparator v) t x
      (hv.of_le (by exact (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le))
  have hgrad : SingularClosure.gradient (fun y => p y t) x = _root_.gradient (fun y => p y t) x := by
    change _ = _root_.gradient (fun y => (ComparatorBridge.fromComparator p) (t, y)) x
    rw [← ComparatorBridge.gradient_eq (ComparatorBridge.fromComparator p) t x]
    ext i
    simp [SingularClosure.gradient, NavierStokes.ProblemStatement.pressureGradient,
      ComparatorBridge.fromComparator, NavierStokes.ProblemStatement.coordinateVector,
      unitVector, Finset.sum_apply, Pi.single_apply]
  rw [hlap, hgrad]
  change derivWithin (v x) (Ici 0) t + fderiv ℝ (fun y => v y t) x (v x t) + _ = _
  rw [h.navier_stokes x t ht]
  simp

/-- A smooth comparator solution with the E6 datum yields a native global
solution, including both spatial mean conditions and the equation at time zero. -/
private theorem regular_of_comparator {ν : ℝ} (a : SmoothDatum) {v : Vec → ℝ → Vec}
    {p : Vec → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν a.val (fun _ _ => 0) v p) :
    Regular3 ν a.val := by
  let u : Velocity := fun t x => v x t
  let raw : Pressure := fun t x => p x t
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => u z.1 z.2) forwardSpacetime :=
    (ComparatorBridge.fromComparator_smooth h.velocity_smooth).mono (fun z hz => ⟨hz, mem_univ _⟩)
  have hp : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => raw z.1 z.2) forwardSpacetime :=
    (ComparatorBridge.fromComparator_smooth h.pressure_smooth).mono (fun z hz => ⟨hz, mem_univ _⟩)
  have hup : ∀ t : ℝ, 0 ≤ t → SpatialPeriodic (u t) := h.isOnePeriodic_velocity
  have hpp : ∀ t : ℝ, 0 ≤ t → SpatialPeriodic (raw t) := h.isOnePeriodic_pressure
  have hdiv (t : ℝ) (ht : 0 ≤ t) (x : Vec) : divergence (u t) x = 0 := by
    exact (ComparatorBridge.divergence_eq (ComparatorBridge.fromComparator v) t x).trans
      (h.div_free x t ht)
  have heq (t : ℝ) (ht : 0 ≤ t) (x : Vec) :
      timeDerivative u t x + convection (u t) x + SingularClosure.gradient (raw t) x =
        ν • laplacian (u t) x := comparator_momentum h t ht x
  have hinit : u 0 = a.val := funext h.initial_condition
  have hmean : MeanZero (u 0) := hinit ▸ a.property.mean_zero
  obtain ⟨hqs, hqp, hqm, hgrad⟩ := clayNormalizedPressure_spec hp hpp
  refine ⟨u, clayNormalizedPressure raw, hu, hqs, hup, hqp, hdiv, ?_, hinit,
    periodic_velocity_mean_zero ν u raw hu hp hup hpp hdiv heq hmean, hqm⟩
  intro t ht x
  rw [hgrad]
  exact heq t ht x

/-- At the witness viscosity the same smooth datum supplied by node 20
rules out every periodic comparator solution with identically zero force. -/
theorem clay_zero_force_of_torus_conjecture (ν : ℝ) (hν : 0 < ν)
    (hpass : TorusHeisenbergEhrenfestConjecture ν hν) :
    ∃ a : Vec → Vec, Comparator.InitialVelocityConditionPeriodic a ∧
      ¬ ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ),
        Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν a (fun _ _ => 0) v p := by
  obtain ⟨a, H, hH, htop⟩ := hpass
  obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hirregular := (torus_heisenbergEhrenfest_obstruction ν hν a F H hH htop).2.1
  refine ⟨a.val, comparator_initial a, ?_⟩
  rintro ⟨v, q, hs⟩
  exact hirregular (regular_of_comparator a hs)

/-- Fefferman's periodic breakdown alternative D in the pinned comparator's
types. One E6 witness gives a zero-force counterexample at every positive viscosity. -/
theorem clay_periodic_breakdown_of_torus_conjecture {μ : ℝ} (hμ : 0 < μ)
    (hpass : TorusHeisenbergEhrenfestConjecture μ hμ) (ν : ℝ) (hν : 0 < ν) :
    ∃ (u₀ : Vec → Vec) (f : Vec → ℝ → Vec), Comparator.InitialVelocityConditionPeriodic u₀ ∧
      Comparator.ForceConditionPeriodic f ∧ ¬ ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ),
        Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ f v p := by
  obtain ⟨a, ha, hbad⟩ := ClayViscosity.obstruction_all_viscosities hμ
    (clay_zero_force_of_torus_conjecture μ hμ hpass) ν hν
  exact ⟨a, fun _ _ => 0, ha, comparator_zero_force, hbad⟩

end StrongMeasureman.AllDimensions
