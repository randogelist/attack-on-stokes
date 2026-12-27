import MMSMPhysical.Spine.Frontier
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# P01. A fixed Gaussian product and deterministic synthesis on each physical core

This specializes the coordinate and translation arguments of
`Spine.Bridges.O5_GaussianRealisation` at attack-on-stokes revision
`6c42b6d2f19442d30f5ec75e2d510b6d064e3fb1`. It uses the scalar limit lemma
from MMSMPhysical r3. The law below is the pushforward of the given sampler.
All scalar laws, variance limits and support follow from deterministic input.

The physical mode lists, their dense spans and the measurable weighted
series limits remain to be supplied. On the unit three-torus the registered
index is the positive half lattice times Fin 2 times Bool. Include the factor
exp (−|k|²) in the mode multiplying the normalized real polarized wave.
Identification with any prescribed sampler requires the actual sampling map
or a proof of equality of pushforwards. No evolution is used here.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory BTierLeanTreeMirror
open AttackOnStokes.Bridges
open scoped Topology NNReal ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- The topology of all jets separates physical periodic data already at order zero. -/
private theorem periodicT2 (d : ℕ) :
    letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
    T2Space (TorusCore d) := by
  letI : TopologicalSpace (TorusCore d) := D2_TORUS.physicalTopology d
  let J := fun v : TorusCore d => fun w j => D2_TORUS.jetMap v w j
  have hi : Topology.IsInducing J := ⟨rfl⟩
  refine T2Space.of_injective_continuous (f := J) ?_ hi.continuous
  intro u v huv
  apply Subtype.ext
  funext x
  apply WithLp.ofLp_injective 2
  funext j
  have h : D2_TORUS.jetMap u [] j x = D2_TORUS.jetMap v [] j x :=
    congrArg (fun f => f [] j x) huv
  rw [D2_TORUS.jetMap_eq, D2_TORUS.jetMap_eq] at h
  exact Complex.ofReal_injective h

theorem dataT2 (i : MMSM.Case) : T2Space (Data i) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact periodicT2 d.val
  | wholeSpace => exact inferInstanceAs (T2Space (WholeCore d.val))

/-- Independent centered normals of unit variance, indexed by the original modes. -/
def noise (ι : Type) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι => gaussianReal 0 1)

instance noise_probability (ι : Type) : IsProbabilityMeasure (noise ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ι => gaussianReal 0 1)))

section Coordinates

variable {ι : Type}

theorem coordinate_law (j : ι) :
    (noise ι).map (fun ω => ω j) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ _

private theorem secondMoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

/-- Every summable nonnegative deterministic weight controls almost every input. -/
theorem weighted_coordinates [Countable ι] (b : ι → ℝ)
    (hb : ∀ j, 0 ≤ b j) (hs : Summable b) :
    ∀ᵐ ω ∂noise ι, Summable (fun j => b j * |ω j|) := by
  let Z (j : ι) (ω : ι → ℝ) := ENNReal.ofReal (b j * (ω j)^2)
  have hm (j : ι) : Measurable (Z j) :=
    (measurable_const.mul ((measurable_pi_apply j).pow_const 2)).ennreal_ofReal
  have hi (j : ι) : Integrable (fun ω : ι → ℝ => (ω j)^2) (noise ι) := by
    have hg : MemLp id 2 ((noise ι).map (fun ω => ω j)) := by
      rw [coordinate_law]
      exact memLp_id_gaussianReal' 2 (by simp)
    exact ((memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp hg).integrable_sq
  have hsq (j : ι) : (∫ ω, (ω j)^2 ∂noise ι) = 1 := by
    calc
      _ = ∫ x : ℝ, x^2 ∂((noise ι).map (fun ω => ω j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)).symm
      _ = 1 := by rw [coordinate_law, secondMoment]
  have hZ (j : ι) : ∫⁻ ω, Z j ω ∂noise ι = ENNReal.ofReal (b j) := by
    change ∫⁻ ω, ENNReal.ofReal (b j * (ω j)^2) ∂noise ι = _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi j).const_mul (b j))
      (Eventually.of_forall fun _ => mul_nonneg (hb j) (sq_nonneg _)),
      integral_const_mul, hsq, mul_one]
  have hfin : ∫⁻ ω, ∑' j, Z j ω ∂noise ι ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    simpa only [hZ] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with ω hω
  have hs₂ : Summable (fun j => b j * (ω j)^2) := by
    simpa only [Z, ENNReal.toReal_ofReal (mul_nonneg (hb _) (sq_nonneg _))]
      using ENNReal.summable_toReal hω.ne
  refine (hs.add hs₂).of_nonneg_of_le (fun j => mul_nonneg (hb j) (abs_nonneg _)) ?_
  intro j
  have h : |ω j| ≤ 1 + (ω j)^2 := by
    nlinarith [sq_nonneg (|ω j| - 1), sq_abs (ω j)]
  simpa only [mul_add, mul_one, Pi.add_apply] using mul_le_mul_of_nonneg_left h (hb j)

def varianceTerm (x : ℝ) : ℝ≥0 := ⟨x^2, sq_nonneg x⟩

/-- The finite-dimensional marginal is computed directly from independence. -/
theorem finite_law (w : ι → ℝ) (s : Finset ι) :
    (noise ι).map (∑ j ∈ s, fun ω : ι → ℝ => w j * ω j) =
      gaussianReal 0 (∑ j ∈ s, varianceTerm (w j)) := by
  classical
  let X := fun j (ω : ι → ℝ) => w j * ω j
  have hm (j : ι) : Measurable (X j) := measurable_const.mul (measurable_pi_apply j)
  have hi : iIndepFun X (noise ι) :=
    iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1)
      (X := fun j x => w j * x) (fun _ => measurable_const.mul measurable_id')
  have hj (j : ι) : (noise ι).map (X j) = gaussianReal 0 (varianceTerm (w j)) := by
    change (noise ι).map ((w j * ·) ∘ (fun ω : ι → ℝ => ω j)) = _
    have hmul : Measurable (fun x : ℝ => w j * x) := by fun_prop
    rw [← Measure.map_map hmul (measurable_pi_apply j), coordinate_law,
      gaussianReal_map_const_mul, mul_zero, mul_one] <;> rfl
  change (noise ι).map (∑ j ∈ s, X j) = _
  induction s using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var, Pi.zero_def, Measure.map_const]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    simpa using gaussianReal_add_gaussianReal_of_indepFun
      ((hi.indepFun_finsetSum_of_notMem hm hjs).symm) (hj j) ih

private theorem scalar_series [Countable ι] (w : ι → ℝ) (hw : Summable w)
    (Y : (ι → ℝ) → ℝ) (hY : Measurable Y)
    (hy : ∀ᵐ ω ∂noise ι, HasSum (fun j => w j * ω j) (Y ω)) :
    (noise ι).map Y = gaussianReal 0 (∑' j, varianceTerm (w j)) := by
  classical
  have hv : Summable (fun j => varianceTerm (w j)) := by
    have ha := hw.abs
    apply NNReal.summable_coe.mp
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg (w j)) ?_
      (ha.mul_left (∑' j, |w j|))
    intro j
    change (w j)^2 ≤ (∑' i, |w i|) * |w j|
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (ha.le_tsum j (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  obtain ⟨F, hF⟩ := (atTop : Filter (Finset ι)).exists_seq_tendsto
  let X (n : ℕ) := ∑ j ∈ F n, fun ω : ι → ℝ => w j * ω j
  refine FixedLaw.scalar_limit (Y := X) (v := fun n => ∑ j ∈ F n, varianceTerm (w j))
    hY ?_ ?_ (fun n => finite_law w (F n)) ?_
  · intro n
    change Measurable (fun ω => (∑ j ∈ F n, fun z : ι → ℝ => w j * z j) ω)
    simp only [Finset.sum_apply]
    fun_prop
  · filter_upwards [hy] with ω hω
    have h : Tendsto (fun s : Finset ι => ∑ j ∈ s, w j * ω j) atTop (𝓝 (Y ω)) := hω
    simpa only [X, Finset.sum_apply, Function.comp_def] using h.comp hF
  · have h : Tendsto (fun s : Finset ι => ∑ j ∈ s, varianceTerm (w j)) atTop
        (𝓝 (∑' j, varianceTerm (w j))) := hv.hasSum
    exact h.comp hF

end Coordinates

section Translations

variable {ι : Type}

private def replaceOne (j : ι) (p : ℝ × (ι → ℝ)) : ι → ℝ := by
  classical
  exact Function.update p.2 j p.1

private theorem replaceOne_measurable (j : ι) : Measurable (replaceOne j) := by
  classical
  apply measurable_pi_lambda
  intro k
  by_cases hk : k = j
  · subst k
    simpa [replaceOne] using (measurable_fst : Measurable (Prod.fst : ℝ × (ι → ℝ) → ℝ))
  · simpa [replaceOne, Function.update_of_ne hk, Function.comp_def] using
      (measurable_pi_apply k).comp
        (measurable_snd : Measurable (Prod.snd : ℝ × (ι → ℝ) → (ι → ℝ)))

/-- Replacing one coordinate by a fresh standard normal preserves the product. -/
private theorem replaceOne_preserving (j : ι) :
    MeasurePreserving (replaceOne j) ((gaussianReal 0 1).prod (noise ι)) (noise ι) := by
  classical
  refine ⟨replaceOne_measurable j, ?_⟩
  apply Measure.eq_infinitePi (fun _ : ι => gaussianReal 0 1)
  intro s t ht
  rw [Measure.map_apply (replaceOne_measurable j) (.pi s.countable_toSet (fun k _ => ht k))]
  have he : replaceOne j ⁻¹' (Set.pi (s : Set ι) t) =
      (if j ∈ s then t j else Set.univ) ×ˢ Set.pi (↑(s.erase j) : Set ι) t := by
    ext p
    change (∀ k ∈ s, Function.update p.2 j p.1 k ∈ t k) ↔ _
    by_cases hj : j ∈ s
    · simp only [hj, if_true, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨by simpa using h j hj,
          fun k hk => by simpa [Function.update_of_ne hk.1] using h k hk.2⟩
      · rintro ⟨h, hrest⟩ k hk
        by_cases hkj : k = j
        · subst k
          simpa using h
        · simpa [Function.update_of_ne hkj] using hrest k ⟨hkj, hk⟩
    · simp only [hj, if_false, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi,
        Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h k hk
        simpa [Function.update_of_ne hk.1] using h k hk.2
      · intro h k hk
        have hkj : k ≠ j := fun e => hj (e ▸ hk)
        simpa [Function.update_of_ne hkj] using h k ⟨hkj, hk⟩
  rw [he, Measure.prod_prod, noise, Measure.infinitePi_pi _ (fun k _ => ht k)]
  by_cases hj : j ∈ s
  · simpa only [if_pos hj] using Finset.mul_prod_erase s (fun k => gaussianReal 0 1 (t k)) hj
  · simp [hj]

def shift (j : ι) (r : ℝ) (ω : ι → ℝ) : ι → ℝ := by
  classical
  exact Function.update ω j (ω j + r)

theorem shift_nonsingular (j : ι) (r : ℝ) :
    Measure.QuasiMeasurePreserving (shift j r) (noise ι) (noise ι) := by
  classical
  have hm : Measurable (shift j r) := by
    change Measurable ((replaceOne j) ∘ (fun ω : ι → ℝ => (ω j + r, ω)))
    exact (replaceOne_measurable j).comp
      (((measurable_pi_apply j).add measurable_const).prodMk measurable_id)
  have hc : Measure.QuasiMeasurePreserving (fun x : ℝ => x + r)
      (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_add_const, zero_add]
    exact (gaussianReal_absolutelyContinuous r one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hp := replaceOne_preserving j
  have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap hc
    (Measure.QuasiMeasurePreserving.id (noise ι))
  have he : (shift j r) ∘ replaceOne j =
      (replaceOne j) ∘ Prod.map (fun x : ℝ => x + r) id := by
    funext p k
    by_cases hk : k = j <;> simp [shift, replaceOne, hk, Function.update_of_ne]
  refine ⟨hm, ?_⟩
  have h := (hp.quasiMeasurePreserving.comp hprod).absolutelyContinuous
  rw [← he, ← Measure.map_map hm hp.measurable, hp.map_eq] at h
  exact h

variable {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [AddCommGroup D] [Module ℝ D] [ContinuousAdd D] [T2Space D]

/-- Only countably many directions in the span are needed. This avoids
assuming a second-countability instance for the ambient space. -/
private theorem series_support (v : ι → D) (X : (ι → ℝ) → D) (hm : Measurable X)
    (hs : ∀ᵐ ω ∂noise ι, HasSum (fun j => ω j • v j) (X ω))
    (hd : ∃ u : ℕ → D, DenseRange u ∧ ∀ n, u n ∈ Submodule.span ℝ (Set.range v)) :
    ((noise ι).map X).IsOpenPosMeasure := by
  classical
  have ht (j : ι) (r : ℝ) : ∀ᵐ ω ∂noise ι, X (shift j r ω) = X ω + r • v j := by
    filter_upwards [hs, (shift_nonsingular j r).ae hs] with ω hω hω'
    have h := hω.add (hasSum_ite_eq j (r • v j))
    change HasSum (fun k => ω k • v k + (if k = j then r • v j else 0))
      (X ω + r • v j) at h
    have he : (fun k => ω k • v k + (if k = j then r • v j else 0)) =
        (fun k => shift j r ω k • v k) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [shift, add_smul]
      · simp [shift, hk, Function.update_of_ne]
    rw [he] at h
    exact hω'.unique h
  refine ⟨fun U ho hu hnull => ?_⟩
  rw [Measure.map_apply hm ho.measurableSet] at hnull
  let avoids (b : D) : Prop := ∀ᵐ ω ∂noise ι, X ω + b ∉ U
  have hz : avoids 0 := by
    have ha : ∀ᵐ ω ∂noise ι, X ω ∉ U := measure_eq_zero_iff_ae_notMem.mp hnull
    simpa only [avoids, add_zero] using ha
  have translate {a : D} (ha : a ∈ Submodule.span ℝ (Set.range v)) :
      ∀ b : D, avoids b → avoids (a + b) := by
    induction ha using Submodule.closure_induction with
    | zero => intro b hb; simpa only [zero_add] using hb
    | add a c _ _ ha hc =>
      intro b hb
      rw [add_assoc]
      exact ha _ (hc _ hb)
    | smul_mem r q hq =>
      obtain ⟨j, rfl⟩ := hq
      intro b hb
      unfold avoids at hb ⊢
      filter_upwards [(shift_nonsingular j r).ae hb, ht j r] with ω hω hω'
      change X (shift j r ω) + b ∉ U at hω
      rw [hω', add_assoc] at hω
      exact hω
  obtain ⟨u, hdu, hmem⟩ := hd
  have hall : ∀ᵐ ω ∂noise ι, ∀ n, X ω + u n ∉ U := by
    refine ae_all_iff.mpr fun n => ?_
    simpa only [avoids, add_zero] using translate (hmem n) 0 hz
  obtain ⟨ω, hω⟩ := hall.exists
  obtain ⟨y, hy⟩ := hu
  let V := (fun z : D => X ω + z) ⁻¹' U
  have htrans : Continuous (fun z : D => X ω + z) := continuous_const.add continuous_id
  have hop : IsOpen V := ho.preimage htrans
  have hv : -X ω + y ∈ V := by
    change X ω + (-X ω + y) ∈ U
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hy
  obtain ⟨_, hz', n, rfl⟩ := mem_closure_iff.mp (hdu _) V hop hv
  exact hω n hz'

end Translations

/-- The envelope can be chosen separately from the modes. For the standard
rapidly damped dense sequence use 2⁻ʲ. For the registered torus modes one can
use exp (−|k|² / 2), which absorbs every fixed polynomial derivative loss. -/
structure Sampler where
  Index : MMSM.Case → Type
  countable : ∀ i, Countable (Index i)
  mode : ∀ i, Index i → Data i
  weight : ∀ i, Index i → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  summable : ∀ i, Summable (weight i)
  sample : ∀ i, (Index i → ℝ) → Data i
  measurable : ∀ i, Measurable (sample i)
  converges : ∀ i (ω : Index i → ℝ), Summable (fun j => weight i j * |ω j|) →
    HasSum (fun j => ω j • mode i j) (sample i ω)
  total : ∀ i, ∃ u : ℕ → Data i, DenseRange u ∧
    ∀ n, u n ∈ Submodule.span ℝ (Set.range (mode i))

namespace Sampler

variable (s : Sampler) (i : MMSM.Case)

theorem ae_series :
    ∀ᵐ ω ∂noise (s.Index i), HasSum (fun j => ω j • s.mode i j) (s.sample i ω) := by
  letI : Countable (s.Index i) := s.countable i
  exact (weighted_coordinates (s.weight i) (s.nonneg i) (s.summable i)).mono
    (fun ω hω => s.converges i ω hω)

theorem summable_modes : Summable (s.mode i) := by
  have h := s.converges i (fun _ => 1) (by simpa using s.summable i)
  simpa only [one_smul] using h.summable

/-- Each scalar projection is normal with its exact series variance. -/
theorem projection (L : StrongDual ℝ (Data i)) :
    ((noise (s.Index i)).map (s.sample i)).map L =
      gaussianReal 0 (∑' j, varianceTerm (L (s.mode i j))) := by
  letI : Countable (s.Index i) := s.countable i
  rw [Measure.map_map L.continuous.measurable (s.measurable i)]
  refine scalar_series (fun j => L (s.mode i j)) ((s.summable_modes i).mapL L)
    _ (L.continuous.measurable.comp (s.measurable i)) ?_
  filter_upwards [s.ae_series i] with ω hω
  simpa only [Function.comp_apply, map_smul, smul_eq_mul, mul_comm] using hω.mapL L

theorem full_support :
    ((noise (s.Index i)).map (s.sample i)).IsOpenPosMeasure := by
  letI : T2Space (Data i) := dataT2 i
  exact series_support (s.mode i) (s.sample i) (s.measurable i) (s.ae_series i) (s.total i)

end Sampler

/-- No law, flow, viscosity or exceptional event is an input to the construction. -/
def laws (s : Sampler) : Laws := fun i =>
  { μ := (noise (s.Index i)).map (s.sample i)
    prob := Measure.isProbabilityMeasure_map (s.measurable i).aemeasurable
    borel := inferInstance
    gaussian := isGaussian_of_map_eq_gaussianReal fun L => ⟨0, _, s.projection i L⟩
    centered := by
      intro L
      have h : (∫ x, x ∂(((noise (s.Index i)).map (s.sample i)).map L)) = 0 := by
        rw [s.projection i L, integral_id_gaussianReal]
      rw [integral_map_of_stronglyMeasurable L.continuous.measurable
        measurable_id'.stronglyMeasurable] at h
      exact h
    support := s.full_support i }

theorem law_eq (s : Sampler) (i : MMSM.Case) :
    law (laws s) i = (noise (s.Index i)).map (s.sample i) := rfl

theorem law_eq_of_ae_eq (s : Sampler) (i : MMSM.Case)
    (X : (s.Index i → ℝ) → Data i)
    (h : s.sample i =ᵐ[noise (s.Index i)] X) :
    law (laws s) i = (noise (s.Index i)).map X :=
  Measure.map_congr h

end MMSMPhysical.CXCore
end
