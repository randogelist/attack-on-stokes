import StrongMeasuremanRegisteredTorus

/-! A finite product Gaussian observation on a deterministic time interval,
using the same initial field and spherical Galerkin equation as SM-T08. -/

namespace StrongMeasureman.TorusGaussian

open Set Filter MeasureTheory ProbabilityTheory Measureman SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- Finite product probability of exceeding the action threshold before time T. -/
def fixedWindowMarginalTail (ν : ℝ) (hν : 0 < ν) (T : ℝ) (n M : ℕ) : ℝ :=
  (Measure.pi (fun _ : retainedInputs n => gaussianReal 0 1)).real
    {x | (M : ℝ≥0∞) < action (torusDensity ν hν
      (datum (GaussianMarginals.zeroExtend (retainedInputs n) x))) T n}

theorem sample_fixedWindowTail_eq_marginal (ν : ℝ) (hν : 0 < ν) (T : ℝ) (n M : ℕ) :
    standardLaw.real {ω | (M : ℝ≥0∞) < action (torusDensity ν hν (datum ω)) T n} =
      fixedWindowMarginalTail ν hν T n M := by
  let J := retainedInputs n
  let U := {x : J → ℝ | (M : ℝ≥0∞) < action (torusDensity ν hν
    (datum (GaussianMarginals.zeroExtend J x))) T n}
  have hm : MeasurableSet U := by
    apply measurableSet_lt measurable_const
    exact measurable_torusAction ν hν (datum ∘ GaussianMarginals.zeroExtend J)
      (fun x => ((measurable_periodicCodeDatum_eval x).comp measurable_synthesis).comp
        (GaussianMarginals.measurable_zeroExtend J)) (fun _ => T) measurable_const n
  change _ = (Measure.pi (fun _ : J => gaussianReal 0 1)).real U
  have hp : standardLaw.map (J.restrict (π := fun _ => ℝ)) =
      Measure.pi (fun _ : J => gaussianReal 0 1) := Measure.infinitePi_map_restrict _
  rw [← hp]
  unfold Measure.real
  rw [Measure.map_apply (Finset.measurable_restrict J) hm]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [retainsCutoff n] with ω hω
  apply propext
  change ((M : ℝ≥0∞) < action (torusDensity ν hν (datum ω)) T n) ↔ _
  rw [torusAction_congr ν hν n T hω]
  rfl

theorem field_failure_eq_sample_failure (ν : ℝ) (hν : 0 < ν) :
    fieldLaw.real (RegisteredTorus.admitted ν hν)ᶜ =
      standardLaw.real {ω | ¬Regular3 ν (datum ω).val} := by
  unfold Measure.real fieldLaw
  rw [Measure.map_apply measurable_synthesis (RegisteredTorus.measurableSet_admitted ν hν).compl]
  rw [RegisteredTorus.admitted, PhysicalFamily.field_event_eq_regular]
  rfl

end
end StrongMeasureman.TorusGaussian
