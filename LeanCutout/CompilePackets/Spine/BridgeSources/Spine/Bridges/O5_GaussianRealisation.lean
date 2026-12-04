import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! # O5: fixed Gaussian on a smooth Frechet core

Dimension- and domain-independent generalization of the registered T3
Gaussian series. The supplied modes are already scaled (nonzero weights
are absorbed into the modes). No PDE, admission, or coverage assumptions
enter this module.

For a concrete smooth solenoidal core, the deterministic supplies are
its complete countably seminormed topology, a dense linear span of the
modes, and summability in each defining seminorm. The probability law is
then constructed as a pushforward of independent standard normals.
It has centered scalar Gaussian observations and full support.

Source candidate only; native compilation and concrete core adapters
are not asserted by publication.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.O5Gaussian

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

abbrev Sample (ι : Type*) := ι → ℝ

def standardLaw (ι : Type*) : Measure (Sample ι) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

instance standardProbability (ι : Type*) : IsProbabilityMeasure (standardLaw ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

section Scalars

variable {ι : Type*} [Countable ι]

theorem coord_law (j : ι) :
    (standardLaw ι).map (fun ω : Sample ι => ω j) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ _

private theorem normal_sq_integral :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h : Var[id; gaussianReal 0 1] = (1 : ℝ) := by
    simpa using (variance_id_gaussianReal (μ := 0) (v := 1))
  simpa [variance_eq_integral measurable_id.aemeasurable, integral_id_gaussianReal]
    using h

/-- Tonelli with the unit variance of each coordinate. -/
theorem ae_summable_weighted_sq (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable w) :
    ∀ᵐ ω ∂standardLaw ι, Summable (fun j => w j * (ω j)^2) := by
  let Z (j : ι) (ω : Sample ι) := ENNReal.ofReal (w j * (ω j)^2)
  have hmeas (j : ι) : Measurable (Z j) :=
    (measurable_const.mul ((measurable_pi_apply j).pow_const 2)).ennreal_ofReal
  have hsq (j : ι) : Integrable (fun ω : Sample ι => (ω j)^2) (standardLaw ι) := by
    have hg : MemLp id 2 ((standardLaw ι).map (fun ω : Sample ι => ω j)) := by
      rw [coord_law]
      exact memLp_id_gaussianReal _
    exact ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hg).integrable_sq
  have hmoment (j : ι) : (∫ ω : Sample ι, (ω j)^2 ∂standardLaw ι) = 1 := by
    calc
      _ = ∫ x : ℝ, x^2 ∂((standardLaw ι).map (fun ω : Sample ι => ω j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable
          (by fun_prop)).symm
      _ = 1 := by rw [coord_law, normal_sq_integral]
  have hZ (j : ι) : ∫⁻ ω, Z j ω ∂standardLaw ι = ENNReal.ofReal (w j) := by
    change ∫⁻ ω, ENNReal.ofReal (w j * (ω j)^2) ∂standardLaw ι = _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hsq j).const_mul (w j))
      (Eventually.of_forall fun _ => mul_nonneg (hw j) (sq_nonneg _)),
      integral_const_mul, hmoment, mul_one]
  have hfinite : ∫⁻ ω, ∑' j, Z j ω ∂standardLaw ι ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hmeas j).aemeasurable)]
    simpa only [hZ] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfinite] with ω hω
  simpa only [Z, ENNReal.toReal_ofReal (mul_nonneg (hw _) (sq_nonneg _))]
    using ENNReal.summable_toReal hω.ne

/-- Absolute weighted coordinates are summable on the same law. -/
theorem ae_summable_weighted_abs (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : Summable w) :
    ∀ᵐ ω ∂standardLaw ι, Summable (fun j => w j * |ω j|) := by
  filter_upwards [ae_summable_weighted_sq w hw hs] with ω hω
  refine (hs.add hω).of_nonneg_of_le (fun j => mul_nonneg (hw j) (abs_nonneg _)) ?_
  intro j
  have h : |ω j| ≤ 1 + (ω j)^2 := by
    nlinarith [sq_nonneg (|ω j| - 1), sq_abs (ω j)]
  calc
    w j * |ω j| ≤ w j * (1 + (ω j)^2) := mul_le_mul_of_nonneg_left h (hw j)
    _ = w j + w j * (ω j)^2 := by ring

def squareVariance (x : ℝ) : ℝ≥0 := ⟨x^2, sq_nonneg x⟩

private theorem scale_normal (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.property)

private theorem finite_normal_sum (w : ι → ℝ) (s : Finset ι) :
    (standardLaw ι).map (∑ j ∈ s, fun ω : Sample ι => w j * ω j) =
      gaussianReal 0 (∑ j ∈ s, squareVariance (w j)) := by
  classical
  let X := fun j (ω : Sample ι) => w j * ω j
  have hm (j : ι) : Measurable (X j) := measurable_const.mul (measurable_pi_apply j)
  have hi : iIndepFun X (standardLaw ι) :=
    iIndepFun_infinitePi (fun _ => measurable_const.mul measurable_id')
  have hj (j : ι) : (standardLaw ι).map (X j) = gaussianReal 0 (squareVariance (w j)) := by
    change (standardLaw ι).map ((w j * ·) ∘ (fun ω : Sample ι => ω j)) = _
    have hmul : Measurable (fun x : ℝ => w j * x) := by fun_prop
    rw [← Measure.map_map hmul (measurable_pi_apply j), coord_law,
      gaussianReal_map_const_mul, mul_zero, mul_one] <;> rfl
  change (standardLaw ι).map (∑ j ∈ s, X j) = _
  induction s using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var, Pi.zero_def, Measure.map_const]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    simpa using gaussianReal_add_gaussianReal_of_indepFun
      ((hi.indepFun_finsetSum_of_notMem hm hjs).symm) (hj j) ih

/-- Scalar Gaussian limit, generalized from the exact registered torus argument. -/
theorem map_of_ae_hasSum_weighted_normals (w : ι → ℝ)
    (hw : Summable (fun j => squareVariance (w j))) (Y : Sample ι → ℝ)
    (hY : Measurable Y)
    (hs : ∀ᵐ ω ∂standardLaw ι, HasSum (fun j => w j * ω j) (Y ω)) :
    (standardLaw ι).map Y = gaussianReal 0 (∑' j, squareVariance (w j)) := by
  classical
  let V := fun s : Finset ι => ∑ j ∈ s, squareVariance (w j)
  let v := ∑' j, squareVariance (w j)
  let X := fun s : Finset ι => ∑ j ∈ s, fun ω : Sample ι => w j * ω j
  have hm (s : Finset ι) : Measurable (X s) := by
    change Measurable (fun ω => (∑ j ∈ s, fun ω : Sample ι => w j * ω j) ω)
    simp only [Finset.sum_apply]
    fun_prop
  have h₁ : TendstoInDistribution X atTop Y (fun _ => standardLaw ι) (standardLaw ι) :=
    tendstoInDistribution_of_ae_tendsto (fun s => (hm s).aemeasurable) hY.aemeasurable
      (hs.mono fun ω hω => by simpa [X, HasSum, Finset.sum_apply] using hω)
  have hV : Tendsto V atTop (𝓝 v) := hw.hasSum
  let Z := fun (s : Finset ι) (x : ℝ) => Real.sqrt (V s) * x
  let z := fun x : ℝ => Real.sqrt v * x
  have h₂ : TendstoInDistribution Z atTop z (fun _ => gaussianReal 0 1) (gaussianReal 0 1) :=
    tendstoInDistribution_of_ae_tendsto (fun _ => (measurable_const.mul measurable_id).aemeasurable)
      (measurable_const.mul measurable_id).aemeasurable (ae_of_all _ fun x =>
        ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (NNReal.continuous_coe.continuousAt.tendsto.comp hV)).mul_const x))
  have hsame (s : Finset ι) : (standardLaw ι).map (X s) = (gaussianReal 0 1).map (Z s) :=
    (finite_normal_sum w s).trans (scale_normal (V s)).symm
  have h₃ : TendstoInDistribution X atTop z (fun _ => standardLaw ι) (gaussianReal 0 1) := by
    refine ⟨fun s => (hm s).aemeasurable, h₂.aemeasurable_limit, ?_⟩
    apply h₂.tendsto.congr'
    exact .of_forall fun s => Subtype.ext (hsame s).symm
  exact (tendstoInDistribution_unique X h₁ h₃).trans (scale_normal v)

end Scalars

section Frechet

variable {E ι : Type*} [Countable ι]
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [CompleteSpace E] [T2Space E] [SecondCountableTopology E]
    [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Absolute summability in all defining seminorms gives actual convergence
in the complete smooth topology, not merely in its L² completion. -/
theorem summable_of_seminorms (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (f : ι → E) (hf : ∀ n : ℕ, Summable (fun j => p n (f j))) : Summable f := by
  classical
  rw [summable_iff_vanishing]
  intro U hU
  obtain ⟨I, ε, hε, hsub⟩ := (hp.mem_nhds_iff (0 : E) U).mp hU
  have htail (n : ℕ) : ∃ J : Finset ι, ∀ K : Finset ι, Disjoint K J →
      ∑ j ∈ K, p n (f j) ∈ Metric.ball (0 : ℝ) ε :=
    (summable_iff_vanishing.mp (hf n)) _ (Metric.ball_mem_nhds _ hε)
  choose J hJ using htail
  refine ⟨I.biUnion J, ?_⟩
  intro K hdis
  apply hsub
  rw [Seminorm.mem_ball_zero]
  apply Seminorm.finset_sup_apply_lt hε
  intro n hn
  have hd : Disjoint K (J n) := hdis.mono_right (Finset.subset_biUnion_of_mem J hn)
  have hsmall := hJ n K hd
  have hn0 : 0 ≤ ∑ j ∈ K, p n (f j) := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hs : ∑ j ∈ K, p n (f j) < ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hn0] using hsmall
  have hsum (A : Finset ι) : p n (∑ j ∈ A, f j) ≤ ∑ j ∈ A, p n (f j) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (map_add_le_add (p n) _ _).trans (add_le_add le_rfl ih)
  exact (hsum K).trans_lt hs

def synthesis (v : ι → E) (ω : Sample ι) : E := ∑' j, (ω j) • v j

theorem measurable_synthesis (v : ι → E) : Measurable (synthesis v) := by
  haveI : (𝓝 (0 : E)).IsCountablyGenerated := inferInstance
  haveI : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  haveI : TopologicalSpace.IsCompletelyPseudoMetrizableSpace E := inferInstance
  letI : MeasurableAdd₂ E := ⟨continuous_add.measurable⟩
  exact Measurable.tsum (fun j => (measurable_pi_apply j).smul measurable_const)

theorem ae_hasSum_synthesis (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j))) :
    ∀ᵐ ω ∂standardLaw ι, HasSum (fun j => (ω j) • v j) (synthesis v ω) := by
  have h : ∀ᵐ ω ∂standardLaw ι, ∀ n : ℕ,
      Summable (fun j => p n (v j) * |ω j|) :=
    ae_all_iff.mpr (fun n => ae_summable_weighted_abs
      (fun j => p n (v j)) (fun _ => apply_nonneg _ _) (hv n))
  filter_upwards [h] with ω hω
  apply (summable_of_seminorms p hp _ ?_).hasSum
  intro n
  simpa [map_smul_eq_mul, Real.norm_eq_abs, mul_comm] using hω n

/-- The probability law lives on the original smooth core E. -/
def fieldLaw (v : ι → E) : Measure E := (standardLaw ι).map (synthesis v)

instance fieldProbability (v : ι → E) : IsProbabilityMeasure (fieldLaw v) :=
  Measure.isProbabilityMeasure_map (measurable_synthesis v).aemeasurable

private theorem dual_variances_summable (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j))) (L : E →L[ℝ] ℝ) :
    Summable (fun j => squareVariance (L (v j))) := by
  have hw : Summable (fun j => L (v j)) := (summable_of_seminorms p hp v hv).mapL L
  have ha := hw.abs
  apply NNReal.summable_coe.mp
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg (L (v j))) ?_
    (ha.mul_left (∑' i, |L (v i)|))
  intro j
  change (L (v j))^2 ≤ (∑' i, |L (v i)|) * |L (v j)|
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum j (fun i _ => abs_nonneg _)) (abs_nonneg _)

theorem map_dual_fieldLaw (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j))) (L : E →L[ℝ] ℝ) :
    (fieldLaw v).map L = gaussianReal 0 (∑' j, squareVariance (L (v j))) := by
  rw [fieldLaw, Measure.map_map L.continuous.measurable (measurable_synthesis v)]
  apply map_of_ae_hasSum_weighted_normals _ (dual_variances_summable p hp v hv L) _
    (L.continuous.measurable.comp (measurable_synthesis v))
  filter_upwards [ae_hasSum_synthesis p hp v hv] with ω hω
  simpa [map_smul, mul_comm, Function.comp_def] using hω.mapL L

theorem isGaussian_fieldLaw (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j))) :
    IsGaussian (fieldLaw v) :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨0, _, map_dual_fieldLaw p hp v hv L⟩

end Frechet

section Support

variable {ι : Type*} [Countable ι]

private def resample (i : ι) (p : ℝ × Sample ι) : Sample ι := by
  classical
  exact Function.update p.2 i p.1

private theorem measurable_resample (i : ι) : Measurable (resample i) := by
  classical
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simpa [resample] using (measurable_fst : Measurable (Prod.fst : ℝ × Sample ι → ℝ))
  · simpa [resample, Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Sample ι → Sample ι))

private theorem resample_preserving (i : ι) :
    MeasurePreserving (resample i) ((gaussianReal 0 1).prod (standardLaw ι)) (standardLaw ι) := by
  classical
  refine ⟨measurable_resample i, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_resample i) (.pi s.countable_toSet (fun j _ => ht j))]
  have he : resample i ⁻¹' (Set.pi (s : Set ι) t) =
      (if i ∈ s then t i else Set.univ) ×ˢ Set.pi (↑(s.erase i) : Set ι) t := by
    ext p
    change (∀ j ∈ s, Function.update p.2 i p.1 j ∈ t j) ↔ _
    by_cases hi : i ∈ s
    · simp only [hi, if_true, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨by simpa using h i hi, fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2⟩
      · rintro ⟨h, hrest⟩ j hj
        by_cases hji : j = i
        · subst j
          simpa using h
        · simpa [Function.update_of_ne hji] using hrest j ⟨hji, hj⟩
    · simp only [hi, if_false, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi,
        Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h j hj
        simpa [Function.update_of_ne hj.1] using h j hj.2
      · intro h j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simpa [Function.update_of_ne hji] using h j ⟨hji, hj⟩
  rw [he, Measure.prod_prod, standardLaw, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · simpa only [if_pos hi] using Finset.mul_prod_erase s (fun j => gaussianReal 0 1 (t j)) hi
  · simp [hi]

def shiftCoordinate (i : ι) (r : ℝ) (ω : Sample ι) : Sample ι := by
  classical
  exact Function.update ω i (ω i + r)

theorem quasiMeasurePreserving_shift (i : ι) (r : ℝ) :
    Measure.QuasiMeasurePreserving (shiftCoordinate i r) (standardLaw ι) (standardLaw ι) := by
  classical
  have hm : Measurable (shiftCoordinate i r) := by
    change Measurable ((resample i) ∘ (fun ω : Sample ι => (ω i + r, ω)))
    exact (measurable_resample i).comp (((measurable_pi_apply i).add measurable_const).prodMk measurable_id)
  have hc : Measure.QuasiMeasurePreserving (fun x : ℝ => x + r) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_add_const, zero_add]
    exact (gaussianReal_absolutelyContinuous r one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hp := resample_preserving i
  have hprod := hc.prodMap (Measure.QuasiMeasurePreserving.id (standardLaw ι))
  have he : (shiftCoordinate i r) ∘ resample i =
      (resample i) ∘ Prod.map (fun x : ℝ => x + r) id := by
    funext p j
    by_cases hj : j = i <;> simp [shiftCoordinate, resample, hj, Function.update_of_ne]
  refine ⟨hm, ?_⟩
  have h := (hp.quasiMeasurePreserving.comp hprod).absolutelyContinuous
  rw [← he, ← Measure.map_map hm hp.measurable, hp.map_eq] at h
  exact h

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [SecondCountableTopology E]
    [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translating along any one of the scaled generators preserves null sets. -/
theorem modeTranslation_ac (v : ι → E)
    (hs : ∀ᵐ ω ∂standardLaw ι, HasSum (fun j => ω j • v j) (synthesis v ω))
    (i : ι) (r : ℝ) :
    (fieldLaw v).map (fun x => x + r • v i) ≪ fieldLaw v := by
  classical
  have hq := quasiMeasurePreserving_shift i r
  have hshift : (fun x => x + r • v i) ∘ synthesis v =ᵐ[standardLaw ι]
      synthesis v ∘ shiftCoordinate i r := by
    filter_upwards [hs, hq.ae hs] with ω hω hω'
    have h := hω.add (hasSum_ite_eq i (r • v i))
    have he : (fun j => ω j • v j + (if j = i then r • v i else 0)) =
        (fun j => shiftCoordinate i r ω j • v j) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [shiftCoordinate, add_smul]
      · simp [shiftCoordinate, hj, Function.update_of_ne]
    exact (he ▸ h).unique hω'
  have hm : Measurable (fun x : E => x + r • v i) :=
    (continuous_id.add continuous_const).measurable
  rw [fieldLaw, Measure.map_map hm (measurable_synthesis v), Measure.map_congr hshift,
    ← Measure.map_map (measurable_synthesis v) hq.measurable]
  exact hq.absolutelyContinuous.map (measurable_synthesis v)

/-- Full support follows from dense span and single-coordinate
quasi-invariance, not from small-data regularity. -/
theorem fullSupport_fieldLaw (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j)))
    (hd : Dense (↑(Submodule.span ℝ (range v)) : Set E)) :
    (fieldLaw v).support = univ := by
  let μ := fieldLaw v
  let V := Submodule.span ℝ (range v)
  have hs := ae_hasSum_synthesis p hp v hv
  have hmode (i : ι) (r : ℝ) (x : E) (hx : x ∈ μ.support) :
      x + r • v i ∈ μ.support := by
    apply (modeTranslation_ac v hs i r).support_mono
    rw [Measure.mem_support_iff_forall]
    intro U hU
    let T (y : E) := y + r • v i
    have hc : Continuous T := continuous_id.add continuous_const
    exact lt_of_lt_of_le ((Measure.mem_support_iff_forall x).mp hx _ (hc.continuousAt hU))
      (Measure.le_map_apply hc.measurable.aemeasurable U)
  have hspan {w : E} (hw : w ∈ V) : ∀ x ∈ μ.support, x + w ∈ μ.support := by
    induction hw using Submodule.closure_induction with
    | zero => intro x hx; simpa only [add_zero] using hx
    | add u w _ _ hu hw =>
      intro x hx
      simpa only [add_assoc] using hw (x + u) (hu x hx)
    | smul_mem r q hq =>
      obtain ⟨i, rfl⟩ := hq
      exact hmode i r
  obtain ⟨x, hx⟩ := Measure.nonempty_support (NeZero.ne μ)
  apply Set.eq_univ_of_forall
  intro y
  let T (z : E) := x + z
  have hc : IsClosed (T ⁻¹' μ.support) :=
    Measure.isClosed_support.preimage (continuous_const.add continuous_id)
  have hcl := closure_minimal (fun z hz => hspan hz x hx) hc
  have hy : x + (y - x) ∈ μ.support := hcl (hd (y - x))
  have he : x + (y - x) = y := by abel
  rwa [he] at hy

/-- Main Gaussian supply theorem, with a fixed positive mass law and
centered scalar observations, for any deterministic smooth mode supply. -/
theorem GGH_FIXED_GAUSSIAN_OF_SEMINORM_MODES
    (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (v : ι → E) (hv : ∀ n : ℕ, Summable (fun j => p n (v j)))
    (hd : Dense (↑(Submodule.span ℝ (range v)) : Set E)) :
    IsProbabilityMeasure (fieldLaw v) ∧ IsGaussian (fieldLaw v) ∧
      (fieldLaw v).support = univ ∧
      (∀ L : E →L[ℝ] ℝ,
        (fieldLaw v).map L = gaussianReal 0 (∑' j, squareVariance (L (v j)))) :=
  ⟨inferInstance, isGaussian_fieldLaw p hp v hv, fullSupport_fieldLaw p hp v hv hd,
    map_dual_fieldLaw p hp v hv⟩

end Support

section DenseSequence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [SecondCountableTopology E]
    [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An explicit positive rescaling depending only on the chosen smooth
core and its defining seminorms, never on viscosity or a PDE budget. -/
def rapidScale (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ)^j / (1 + ∑ n ∈ Finset.range (j + 1), p n (e j))

theorem rapidScale_pos (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) :
    0 < rapidScale p e j := by
  unfold rapidScale
  have hn : 0 ≤ ∑ n ∈ Finset.range (j + 1), p n (e j) :=
    Finset.sum_nonneg (fun _ _ => apply_nonneg _ _)
  exact div_pos (pow_pos (by norm_num) _) (by linarith)

def rapidModes (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (j : ℕ) : E :=
  rapidScale p e j • e j

/-- Beyond each fixed seminorm index the deterministic majorant is geometric. -/
theorem rapidModes_bound (p : ℕ → Seminorm ℝ E) (e : ℕ → E)
    {n j : ℕ} (hn : n ≤ j) :
    p n (rapidModes p e j) ≤ (1 / 2 : ℝ)^j := by
  have hsum : p n (e j) ≤ ∑ k ∈ Finset.range (j + 1), p k (e j) :=
    Finset.single_le_sum (fun k _ => apply_nonneg (p k) (e j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hd : 0 < 1 + ∑ k ∈ Finset.range (j + 1), p k (e j) := by
    linarith [apply_nonneg (p n) (e j)]
  rw [rapidModes, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (rapidScale_pos p e j)]
  unfold rapidScale
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hd).mpr
    (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _))

theorem summable_rapidModes (p : ℕ → Seminorm ℝ E) (e : ℕ → E) (n : ℕ) :
    Summable (fun j => p n (rapidModes p e j)) := by
  have hg : Summable (fun j : ℕ => (1 / 2 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  apply (summable_nat_add_iff n).1
  refine ((summable_nat_add_iff n).2 hg).of_nonneg_of_le
    (fun j => apply_nonneg _ _) (fun j => rapidModes_bound p e (by omega))

theorem dense_span_rapidModes (p : ℕ → Seminorm ℝ E) (e : ℕ → E)
    (hd : Dense (range e)) :
    Dense (↑(Submodule.span ℝ (range (rapidModes p e))) : Set E) := by
  apply hd.mono
  rintro x ⟨j, rfl⟩
  let V := Submodule.span ℝ (range (rapidModes p e))
  have h : rapidModes p e j ∈ V := Submodule.subset_span (mem_range_self j)
  have he := V.smul_mem (rapidScale p e j)⁻¹ h
  change (rapidScale p e j)⁻¹ • (rapidScale p e j • e j) ∈ V at he
  rwa [inv_smul_smul₀ (rapidScale_pos p e j).ne'] at he

/-- For any supplied dense sequence, choose the fixed full-support
centered Gaussian without assuming a random series convergence theorem
or the existence of an appropriate covariance. The concrete smooth
space and its countable defining seminorms still have to be instantiated.
The registered T3 covariance is retained via the more specific mode theorem
above, not replaced by this optional construction. -/
theorem GGH_FIXED_GAUSSIAN_OF_DENSE_SEQUENCE
    (p : ℕ → Seminorm ℝ E) (hp : WithSeminorms p)
    (e : ℕ → E) (hd : Dense (range e)) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ IsGaussian μ ∧
      μ.support = univ ∧
      ∀ L : E →L[ℝ] ℝ, μ.map L =
        gaussianReal 0 (∑' j : ℕ, squareVariance (L (rapidModes p e j))) :=
  ⟨fieldLaw (rapidModes p e),
    GGH_FIXED_GAUSSIAN_OF_SEMINORM_MODES p hp _
      (summable_rapidModes p e) (dense_span_rapidModes p e hd)⟩

end DenseSequence

#check @GGH_FIXED_GAUSSIAN_OF_SEMINORM_MODES
#check @GGH_FIXED_GAUSSIAN_OF_DENSE_SEQUENCE

end
end AttackOnStokes.Bridges.O5Gaussian
