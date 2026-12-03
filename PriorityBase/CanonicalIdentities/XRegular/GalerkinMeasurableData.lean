import XRegular
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Measurability of the exact native Fourier coefficients and QFB waiting time
for a family of smooth periodic fields with measurable point evaluations. -/

open MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction

namespace AttackOnStokes.XRegular

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint evaluation follows from measurability in the sample and spatial smoothness. -/
theorem measurable_smoothDatum_eval (a : Ω → SmoothDatum)
    (ha : ∀ x, Measurable (fun ω => (a ω).val x)) :
    Measurable (fun p : Ω × Vec => (a p.1).val p.2) := by
  have he := measurable_uncurry_of_continuous_of_measurable
    (u := fun x ω => (a ω).val x) (fun ω => (a ω).property.smooth.continuous) ha
  exact he.comp measurable_swap

/-- Each complex component of the physical Fourier integral is measurable in the sample. -/
theorem measurable_datumFourierCoeff (a : Ω → SmoothDatum)
    (ha : ∀ x, Measurable (fun ω => (a ω).val x)) (k : Frequency) (i : Fin 3) :
    Measurable (fun ω => datumFourierCoeff (a ω).val k i) := by
  have he := measurable_smoothDatum_eval a ha
  have hc : Continuous (fourierCharacter k) := by
    unfold fourierCharacter
    fun_prop
  have hi : Measurable (fun p : Ω × Vec => datumFourierIntegrand (a p.1).val k i p.2) := by
    unfold datumFourierIntegrand
    exact ((continuous_star.comp hc).measurable.comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply 2 _ i).measurable.comp he))
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict unitCube)).measurable

/-- The native spherical cutoff samples the original Fourier integral in every retained mode. -/
theorem measurable_canonicalInitialCoeff (ν : ℝ) (hν : 0 < ν) (a : Ω → SmoothDatum)
    (ha : ∀ x, Measurable (fun ω => (a ω).val x)) (n : ℕ) (k : Frequency) (i : Fin 3) :
    Measurable (fun ω => (canonicalFamily ν hν (a ω) n).coeff 0 k i) := by
  simp only [GalerkinSolution.initial]
  by_cases hk : k ∈ cutoffModes (n + 1)
  · simpa only [if_pos hk] using measurable_datumFourierCoeff a ha k i
  · simp only [if_neg hk]
    exact measurable_const

/-- The state used as initial data for the native finite-dimensional coefficient ODE. -/
theorem measurable_restrictFiniteState_initial (ν : ℝ) (hν : 0 < ν)
    (a : Ω → SmoothDatum) (ha : ∀ x, Measurable (fun ω => (a ω).val x)) (n : ℕ) :
    Measurable (fun ω =>
      restrictFiniteState (n + 1) ((canonicalFamily ν hν (a ω) n).coeff 0)) :=
  measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    measurable_canonicalInitialCoeff ν hν a ha n k.val i

/-- The waiting time is calculated from this same datum's physical energy on the unit cube. -/
theorem measurable_torusQFBWindow (ν : ℝ) (a : Ω → SmoothDatum)
    (ha : ∀ x, Measurable (fun ω => (a ω).val x)) :
    Measurable (fun ω => torusQFBWindow ν (a ω)) := by
  have hi := ((measurable_smoothDatum_eval a ha).norm.pow_const 2).stronglyMeasurable
  have hE : Measurable (fun ω => physicalEnergy (a ω).val) := by
    simp only [physicalEnergy_eq_integral_norm_sq]
    exact (hi.integral_prod_right' (ν := volume.restrict unitCube)).measurable
  simp only [torusQFBWindow_eq]
  exact (hE.pow_const 2).div_const _

private theorem continuous_integral_unitCube {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : P → Vec → E}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun p => ∫ x in unitCube, g p x) := by
  have : CompactSpace (↥unitCube) := isCompact_iff_compactSpace.mp isCompact_unitCube
  let μ : Measure (↥unitCube) := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μ := ⟨by
    change (Measure.comap ((↑) : ↥unitCube → Vec) (volume : Measure Vec)) Set.univ < ⊤
    rw [comap_subtype_coe_apply isCompact_unitCube.measurableSet, Set.image_univ,
      Subtype.range_coe]
    exact isCompact_unitCube.measure_lt_top⟩
  let G : C(P × ↥unitCube, E) :=
    ⟨fun q => g q.1 q.2.val, hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let L : C(↥unitCube, E) →L[ℝ] E := L1.integralCLM.comp (ContinuousMap.toLp 1 μ ℝ)
  refine (L.continuous.comp G.curry.continuous).congr fun p => ?_
  rw [← integral_subtype_comap isCompact_unitCube.measurableSet]
  change L1.integralCLM (ContinuousMap.toLp 1 μ ℝ (G.curry p)) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) μ (G.curry p))

/-- If evaluation of a sampled field is jointly continuous, each physical initial coefficient
depends continuously on its parameter. -/
theorem continuous_datumFourierCoeff {P : Type*} [TopologicalSpace P] (a : P → SmoothDatum)
    (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) (k : Frequency) (i : Fin 3) :
    Continuous (fun p => datumFourierCoeff (a p).val k i) := by
  apply continuous_integral_unitCube
  have hc : Continuous (fourierCharacter k) := by unfold fourierCharacter; fun_prop
  exact ((continuous_star.comp hc).comp continuous_snd).mul
    (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp ha))

/-- The entire native initial Galerkin state varies continuously at each fixed cutoff. -/
theorem continuous_restrictFiniteState_initial {P : Type*} [TopologicalSpace P]
    (ν : ℝ) (hν : 0 < ν) (a : P → SmoothDatum)
    (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) (n : ℕ) :
    Continuous (fun p =>
      restrictFiniteState (n + 1) ((canonicalFamily ν hν (a p) n).coeff 0)) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  simp only [restrictFiniteState, GalerkinSolution.initial, if_pos k.property]
  exact continuous_datumFourierCoeff a ha k.val i

/-- Jointly continuous evaluation on the native smooth fields makes their exact QFB horizon
continuous, by integrating the squared norm over the compact physical unit cube. -/
theorem continuous_torusQFBWindow {P : Type*} [TopologicalSpace P] (ν : ℝ) (a : P → SmoothDatum)
    (ha : Continuous (fun q : P × Vec => (a q.1).val q.2)) :
    Continuous (fun p => torusQFBWindow ν (a p)) := by
  have hE : Continuous (fun p => physicalEnergy (a p).val) := by
    simp only [physicalEnergy_eq_integral_norm_sq]
    exact continuous_integral_unitCube (ha.norm.pow 2)
  simp only [torusQFBWindow_eq]
  exact (hE.pow 2).div_const _

/-- The native smooth-field subtype carries the evaluation σ-algebra inherited from fields. -/
theorem measurable_smoothDatum_apply (a : Ω → SmoothDatum) (ha : Measurable a) (x : Vec) :
    Measurable (fun ω => (a ω).val x) :=
  (measurable_pi_apply x).comp (measurable_subtype_coe.comp ha)

#print axioms measurable_restrictFiniteState_initial
#print axioms measurable_torusQFBWindow
#print axioms continuous_restrictFiniteState_initial
#print axioms continuous_torusQFBWindow

end AttackOnStokes.XRegular
