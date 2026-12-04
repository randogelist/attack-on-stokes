import StrongMeasuremanGaussianModes
import Mathlib.MeasureTheory.Measure.Support

/-! # Support of the real Gaussian Fourier field on the three-torus

A translation along a single mode preserves null sets because it changes
only one nondegenerate real normal variate. Closedness then extends this
property to the closed linear span of the modes in the smooth-code topology.
-/

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace StrongMeasureman.TorusGaussian

noncomputable section
set_option backward.isDefEq.respectTransparency false

open TorusModes

local notation "Code" => (Measureman.periodicSmoothData 3 : Type)
local instance : ContinuousAdd Code :=
  ⟨continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))⟩

local instance : ContinuousConstSMul ℝ Code :=
  ⟨fun r => continuous_induced_rng.2 (continuous_subtype_val.const_smul r)⟩

local instance : SecondCountableTopology Code :=
  (inferInstance : PolishSpace Code).toSecondCountableTopology

local instance : HereditarilyLindelofSpace Code := SecondCountableTopology.toHereditarilyLindelof

local instance : MeasurableSpace Code := borel _
local instance : BorelSpace Code := ⟨rfl⟩

private def resample (i : Index) (p : ℝ × Sample) : Sample :=
  Function.update p.2 i p.1

private theorem measurable_resample (i : Index) : Measurable (resample i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simpa [resample] using (measurable_fst : Measurable (Prod.fst : ℝ × Sample → ℝ))
  · simpa [resample, Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Sample → Sample))

private theorem resample_preserving (i : Index) :
    MeasurePreserving (resample i) ((gaussianReal 0 1).prod standardLaw) standardLaw := by
  classical
  refine ⟨measurable_resample i, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_resample i) (.pi s.countable_toSet (fun j _ => ht j))]
  have he : resample i ⁻¹' (Set.pi (s : Set Index) t) =
      (if i ∈ s then t i else Set.univ) ×ˢ Set.pi (↑(s.erase i) : Set Index) t := by
    ext p
    change (∀ j ∈ s, Function.update p.2 i p.1 j ∈ t j) ↔ _
    by_cases hi : i ∈ s
    · simp only [hi, if_true, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨by simpa using h i hi, fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2⟩
      · rintro ⟨hp, hrest⟩ j hj
        by_cases hji : j = i
        · subst j
          simpa using hp
        · simpa [Function.update_of_ne hji] using hrest j ⟨hji, hj⟩
    · simp only [hi, if_false, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi,
        Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h j hj
        simpa [Function.update_of_ne hj.1] using h j hj.2
      · intro h j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simpa [Function.update_of_ne hji] using h j ⟨hji,hj⟩
  rw [he, Measure.prod_prod, standardLaw, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · simpa only [if_pos hi] using
      Finset.mul_prod_erase s (fun j => gaussianReal 0 1 (t j)) hi
  · simp [hi]

/-- Add a constant to one standard coordinate before applying its Fourier scale. -/
def shiftCoordinate (i : Index) (a : ℝ) (ω : Sample) : Sample :=
  Function.update ω i (ω i + a)

/-- Translating one sampled coordinate sends the fixed product law to an
absolutely continuous law. The same result applies to the inverse shift. -/
theorem quasiMeasurePreserving_shiftCoordinate (i : Index) (a : ℝ) :
    QuasiMeasurePreserving (shiftCoordinate i a) standardLaw standardLaw := by
  have hm : Measurable (shiftCoordinate i a) := by
    change Measurable ((resample i) ∘ (fun ω : Sample => (ω i + a, ω)))
    exact (measurable_resample i).comp (((measurable_pi_apply i).add measurable_const).prodMk measurable_id)
  have hc : QuasiMeasurePreserving (fun x : ℝ => x + a) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_add_const, zero_add]
    exact (gaussianReal_absolutelyContinuous a one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hp := resample_preserving i
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap hc (Measure.QuasiMeasurePreserving.id standardLaw)
  have he : (shiftCoordinate i a) ∘ resample i =
      (resample i) ∘ Prod.map (fun x : ℝ => x + a) id := by
    funext p j
    by_cases hj : j = i <;> simp [shiftCoordinate, resample, hj,
      Function.update_of_ne]
  refine ⟨hm, ?_⟩
  have h := (hp.quasiMeasurePreserving.comp hprod).absolutelyContinuous
  rw [← he, ← Measure.map_map hm hp.measurable, hp.map_eq] at h
  exact h

/-- The pushforward of any almost-sure realization of the mode series is
quasi-invariant under adding an arbitrary real multiple of a single mode. -/
theorem fourierModeTranslation_ac (A : Sample → Code) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun j => coefficient j ω • gaussianMode j) (A ω))
    (i : Index) (r : ℝ) :
    (standardLaw.map A).map (fun x => x + r • gaussianMode i) ≪ standardLaw.map A := by
  classical
  let a := r / sigma i.1.1
  have ha : sigma i.1.1 * a = r := by
    dsimp [a]
    field_simp [ne_of_gt (sigma_pos _)]
  have hq := quasiMeasurePreserving_shiftCoordinate i a
  have hshift : (fun x => x + r • gaussianMode i) ∘ A =ᵐ[standardLaw]
      A ∘ shiftCoordinate i a := by
    filter_upwards [hs, hq.ae hs] with ω hω hω'
    have h := hω.add (hasSum_ite_eq i (r • gaussianMode i))
    have he : (fun j => coefficient j ω • gaussianMode j +
        (if j = i then r • gaussianMode i else 0)) =
        (fun j => coefficient j (shiftCoordinate i a ω) • gaussianMode j) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [coefficient, shiftCoordinate, mul_add, ha, add_smul]
      · simp [coefficient, shiftCoordinate, hj, Function.update_of_ne]
    exact (he ▸ h).unique hω'
  have hm : Measurable (fun x : Code => x + r • gaussianMode i) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_map hm hA, Measure.map_congr hshift, ← Measure.map_map hA hq.measurable]
  exact hq.absolutelyContinuous.map hA

private theorem support_eq_span_of_translations {X ι : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [ContinuousAdd X] [ContinuousConstSMul ℝ X]
    [MeasurableSpace X] [BorelSpace X] [HereditarilyLindelofSpace X]
    (μ : Measure X) (hne : μ ≠ 0) (v : ι → X)
    (hu : μ.support ⊆ closure (↑(Submodule.span ℝ (Set.range v)) : Set X))
    (htr : ∀ i (r : ℝ), μ.map (fun x => x + r • v i) ≪ μ) :
    μ.support = closure (↑(Submodule.span ℝ (Set.range v)) : Set X) := by
  let E := Submodule.span ℝ (Set.range v)
  have hmode (i : ι) (r : ℝ) (x : X) (hx : x ∈ μ.support) :
      x + r • v i ∈ μ.support := by
    apply (htr i r).support_mono
    rw [Measure.mem_support_iff_forall]
    intro U hU
    let T (y : X) := y + r • v i
    have hc : Continuous T := continuous_id.add continuous_const
    exact lt_of_lt_of_le ((Measure.mem_support_iff_forall x).mp hx _ (hc.continuousAt hU))
      (Measure.le_map_apply hc.measurable.aemeasurable U)
  have hspan {v : X} (hv : v ∈ E) : ∀ x ∈ μ.support, x + v ∈ μ.support := by
    induction hv using Submodule.closure_induction with
    | zero => intro x hx; simpa only [add_zero] using hx
    | add u v _ _ hu hv =>
      intro x hx
      simpa only [add_assoc] using hv (x + u) (hu x hx)
    | smul_mem r q hq =>
      obtain ⟨i, rfl⟩ := hq
      exact hmode i r
  have hclosed {v : X} (hv : v ∈ E.topologicalClosure) {x : X} (hx : x ∈ μ.support) :
      x + v ∈ μ.support := by
    let F (z : X) := x + z
    have hc : IsClosed (F ⁻¹' μ.support) :=
      Measure.isClosed_support.preimage (continuous_const.add continuous_id)
    exact (closure_minimal (fun y hy => hspan hy x hx) hc) hv
  obtain ⟨x, hx⟩ := Measure.nonempty_support hne
  have hxE : x ∈ E.topologicalClosure := hu hx
  have h0 : (0 : X) ∈ μ.support := by
    simpa only [add_neg_cancel] using hclosed (E.topologicalClosure.neg_mem hxE) hx
  exact Set.Subset.antisymm hu fun v hv => by simpa only [zero_add] using hclosed hv h0

/-- The smooth-code support is exactly the closed real linear span of the
physical solenoidal Fourier modes. -/
theorem support_eq_closed_fourier_span (A : Sample → Code) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun j => coefficient j ω • gaussianMode j) (A ω)) :
    (standardLaw.map A).support =
      closure (↑(Submodule.span ℝ (Set.range gaussianMode)) : Set Code) := by
  let E := Submodule.span ℝ (Set.range gaussianMode)
  have he : ∀ᵐ ω ∂standardLaw, A ω ∈ E.topologicalClosure := by
    filter_upwards [hs] with ω hω
    apply E.isClosed_topologicalClosure.mem_of_tendsto hω
    exact .of_forall fun s => E.le_topologicalClosure (E.sum_mem fun j _ =>
      E.smul_mem _ (Submodule.subset_span (Set.mem_range_self j)))
  apply support_eq_span_of_translations _ ((Measure.map_ne_zero_iff hA.aemeasurable).mpr
    (NeZero.ne standardLaw)) _ _ (fourierModeTranslation_ac A hA hs)
  exact Measure.support_subset_of_isClosed E.isClosed_topologicalClosure
    ((mem_ae_map_iff hA.aemeasurable E.isClosed_topologicalClosure.measurableSet).mpr he)

/-- Every neighborhood of a finite Fourier sum has positive mass for the
fixed field law, even before identifying the closure of the finite sums. -/
theorem fourierSpan_neighborhood_pos (A : Sample → Code) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun j => coefficient j ω • gaussianMode j) (A ω))
    {x : Code} (hx : x ∈ Submodule.span ℝ (Set.range gaussianMode))
    {U : Set Code} (hU : U ∈ 𝓝 x) : 0 < (standardLaw.map A) U := by
  apply (Measure.mem_support_iff_forall x).mp _ U hU
  rw [support_eq_closed_fourier_span A hA hs]
  exact subset_closure hx

/-- Smooth-topology density of the deterministic real mode span is exactly
the remaining condition for full support of any realization of this series. -/
theorem isOpenPosMeasure_iff_dense_fourier_span (A : Sample → Code) (hA : Measurable A)
    (hs : ∀ᵐ ω ∂standardLaw, HasSum (fun j => coefficient j ω • gaussianMode j) (A ω)) :
    (standardLaw.map A).IsOpenPosMeasure ↔
      Dense (↑(Submodule.span ℝ (Set.range gaussianMode)) : Set Code) := by
  have he := support_eq_closed_fourier_span A hA hs
  constructor
  · intro h
    exact dense_iff_closure_eq.mpr (he.symm.trans Measure.support_eq_univ)
  · intro h
    refine ⟨fun U hU ⟨x, hx⟩ => ?_⟩
    have hmem : x ∈ (standardLaw.map A).support := by
      rw [he, h.closure_eq]
      exact Set.mem_univ _
    exact ((Measure.mem_support_iff_forall x).mp hmem U (hU.mem_nhds hx)).ne'

#print axioms fourierSpan_neighborhood_pos
#print axioms isOpenPosMeasure_iff_dense_fourier_span
#print axioms quasiMeasurePreserving_shiftCoordinate
#print axioms fourierModeTranslation_ac
#print axioms support_eq_closed_fourier_span

end
end StrongMeasureman.TorusGaussian
