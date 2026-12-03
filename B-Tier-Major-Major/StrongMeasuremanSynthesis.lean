import StrongMeasuremanDatum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Synthesis in the smooth periodic data code. The sum is taken in the
original Fréchet topology, simultaneously on the physical torus field,
its periodic lift, and every derivative jet. -/

namespace StrongMeasureman
open Filter MeasureTheory Measureman ModifiedNSE
open scoped Topology
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem summable_continuousMaps {ι D V : Type*} [TopologicalSpace D]
    [NormedAddCommGroup V] [CompleteSpace V] (f : ι → C(D,V)) (b : ι → ℝ)
    (hb : Summable b) (hbound : ∀ i x, ‖f i x‖ ≤ b i) : Summable f := by
  let s : C(D,V) := ⟨fun x => ∑' i, f i x,
    continuous_tsum (fun i => (f i).continuous) hb hbound⟩
  refine ⟨s, ContinuousMap.tendsto_of_tendstoLocallyUniformly ?_⟩
  simpa only [s, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
    SummationFilter.unconditional_filter] using
    (tendstoUniformly_tsum hb hbound).tendstoLocallyUniformly

/-- A summable majorant for the physical fields and for each order of the
lifted jets gives convergence to a smooth, mean-zero, solenoidal field. -/
theorem summable_periodicCode {ι : Type*} (f : ι → periodicSmoothData 3)
    (b : ℕ → ι → ℝ) (hb : ∀ n, Summable (b n))
    (hfield : ∀ i x, ‖(f i).val.1 x‖ ≤ b 0 i)
    (hlift : ∀ i x, ‖(f i).val.2.1 x‖ ≤ b 0 i)
    (hjet : ∀ n i x, ‖(f i).val.2.2 n x‖ ≤ b n i) : Summable f := by
  have h₁ := summable_continuousMaps (fun i => (f i).val.1) _ (hb 0) hfield
  have h₂ := summable_continuousMaps (fun i => (f i).val.2.1) _ (hb 0) hlift
  have h₃ (n) := summable_continuousMaps (fun i => (f i).val.2.2 n) _ (hb n) (hjet n)
  let jets := fun n => ∑' i, (f i).val.2.2 n
  have hj : HasSum (fun i => (f i).val.2.2) jets := by
    apply tendsto_pi_nhds.mpr
    intro n
    simpa only [jets, HasSum, Finset.sum_apply] using (h₃ n).hasSum
  have H := h₁.hasSum.prodMk (h₂.hasSum.prodMk hj)
  have Hv : HasSum (fun i => (f i).val)
      (∑' i, (f i).val.1, ∑' i, (f i).val.2.1, jets) := H
  have hm := (isClosed_periodicSmoothData 3).mem_of_tendsto Hv
    (Eventually.of_forall fun s => Submodule.sum_mem _ (fun i _ => (f i).property))
  refine ⟨⟨_,hm⟩, tendsto_subtype_rng.mpr ?_⟩
  simpa only [HasSum, Submodule.coe_sum] using Hv

/-- Synthesize the physical field in the same smooth code that the native
Galerkin action reads. The totalized sum gives zero on nonsummable draws. -/
def periodicSeries {ι Ω : Type*} (modes : ι → periodicSmoothData 3)
    (coeff : Ω → ι → ℝ) (ω : Ω) : periodicSmoothData 3 :=
  ∑' i, coeff ω i • modes i

theorem measurable_periodicSeries {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (modes : ι → periodicSmoothData 3) (coeff : Ω → ι → ℝ)
    (hc : ∀ i, Measurable (fun ω => coeff ω i)) :
    @Measurable Ω _ _ (borel _) (periodicSeries modes coeff) := by
  borelize ↥(periodicSmoothData 3)
  have hadd : Continuous (fun p : periodicSmoothData 3 × periodicSmoothData 3 ↦ p.1 + p.2) :=
    continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))
  let _ : MeasurableAdd₂ ↥(periodicSmoothData 3) := ⟨hadd.measurable⟩
  exact Measurable.tsum (fun i => (hc i).smul measurable_const)

/-- The native action at the draw's own QFB time is measurable for any
coordinatewise measurable series of the prescribed smooth modes. -/
theorem measurable_seriesBudgetAction {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (modes : ι → periodicSmoothData 3) (coeff : Ω → ι → ℝ)
    (hc : ∀ i, Measurable (fun ω => coeff ω i)) (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    Measurable (torusBudgetAction ν hν n ∘ periodicCodeDatum ∘ periodicSeries modes coeff) :=
  measurable_sample_periodicCodeBudgetAction _ (measurable_periodicSeries modes coeff hc) ν hν n

end
end StrongMeasureman
