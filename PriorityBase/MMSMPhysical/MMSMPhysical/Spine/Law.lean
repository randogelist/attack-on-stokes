import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# MM03–04. Fixed Gaussian laws on the measured data spaces

Scalar Gaussian heads converge by characteristic functions. Countably many
nonsingular shifts of the sampler give full support. Neither construction
requires a viscosity, a horizon or a solution map.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped Topology NNReal
set_option autoImplicit false

namespace MMSMPhysical

/-- A Borel probability, centered on every continuous real linear probe,
with positive mass on every nonempty open set in the given topology. -/
structure FixedLaw (D : Type*) [TopologicalSpace D] [MeasurableSpace D]
    [AddCommGroup D] [Module ℝ D] where
  μ : Measure D
  prob : IsProbabilityMeasure μ
  borel : BorelSpace D
  gaussian : IsGaussian μ
  centered : ∀ L : StrongDual ℝ D, (∫ x, L x ∂μ) = 0
  support : μ.IsOpenPosMeasure

namespace FixedLaw

variable {D E : Type*} [TopologicalSpace D] [MeasurableSpace D]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace E] [MeasurableSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Nondegenerate scalar building block of the real coefficient sampler. -/
def standardReal : FixedLaw ℝ where
  μ := gaussianReal 0 1
  prob := inferInstance
  borel := inferInstance
  gaussian := inferInstance
  centered L := by rw [integral_continuousLinearMap_gaussianReal, map_zero]
  support := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

/-- In particular, changing coordinates by a continuous linear surjection
preserves full support. Dense range already suffices. -/
def mapDense [BorelSpace E] (G : FixedLaw D) (T : D →L[ℝ] E)
    (hd : DenseRange T) : FixedLaw E := by
  letI : BorelSpace D := G.borel
  letI : IsProbabilityMeasure G.μ := G.prob
  letI : IsGaussian G.μ := G.gaussian
  letI : G.μ.IsOpenPosMeasure := G.support
  have hm : Measurable T := T.continuous.measurable
  refine ⟨G.μ.map T, Measure.isProbabilityMeasure_map hm.aemeasurable, inferInstance,
    isGaussian_map_of_measurable hm, ?_, ?_⟩
  · intro L
    rw [integral_map_of_stronglyMeasurable hm L.continuous.measurable.stronglyMeasurable]
    exact G.centered (L.comp T)
  · refine ⟨fun U ho hu => ?_⟩
    obtain ⟨y, hy⟩ := hu
    obtain ⟨_, hz, x, rfl⟩ := mem_closure_iff.mp (hd y) U ho hy
    rw [Measure.map_apply hm ho.measurableSet]
    exact (ho.preimage T.continuous).measure_ne_zero G.μ ⟨x, hz⟩

/-- Nullity of a measured bad set excludes an open bad neighborhood. -/
theorem dense_of_null_compl (G : FixedLaw D) {S : Set D}
    (h : G.μ Sᶜ = 0) : Dense S := by
  letI : G.μ.IsOpenPosMeasure := G.support
  intro x
  refine mem_closure_iff.mpr fun U ho hx => ?_
  by_contra hn
  apply ho.measure_ne_zero G.μ ⟨x, hx⟩
  refine measure_mono_null ?_ h
  intro a ha hs
  exact hn ⟨a, ha, hs⟩

section Sampler

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The finite scalar law can be built one independent increment at a time.
The recurrence allows a nonempty first block of the series. -/
theorem finite_heads {Y Z : ℕ → Ω → ℝ} {v w : ℕ → ℝ≥0}
    (hfirst : P.map (Y 0) = gaussianReal 0 (v 0))
    (hinc : ∀ n, P.map (Z n) = gaussianReal 0 (w n))
    (hind : ∀ n, IndepFun (Y n) (Z n) P)
    (hadd : ∀ n, Y (n+1) = Y n + Z n) (hvar : ∀ n, v (n+1) = v n + w n) :
    ∀ n, P.map (Y n) = gaussianReal 0 (v n) := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
    rw [hadd n, hvar n, gaussianReal_add_gaussianReal_of_indepFun (hind n) ih (hinc n),
      zero_add]

/-- The domination for each scalar probe is the norm of the bounded character. -/
private theorem scalar_char_limit {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hx : Measurable X) (hy : ∀ n, Measurable (Y n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) (t : ℝ) :
    Tendsto (fun n => charFun (P.map (Y n)) t) atTop (𝓝 (charFun (P.map X) t)) := by
  let f := innerProbChar t
  have pull (Z : Ω → ℝ) (hz : Measurable Z) :
      charFun (P.map Z) t = ∫ ω, f (Z ω) ∂P := by
    rw [charFun_eq_integral_innerProbChar]
    exact integral_map_of_stronglyMeasurable hz f.continuous.measurable.stronglyMeasurable
  rw [pull X hx]
  have heads : (fun n => charFun (P.map (Y n)) t) =
      (fun n => ∫ ω, f (Y n ω) ∂P) := funext fun n => pull (Y n) (hy n)
  rw [heads]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n ω => f (Y n ω)) (f := fun ω => f (X ω))
    (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
  · exact fun n => (f.continuous.measurable.comp (hy n)).aestronglyMeasurable
  · exact fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm (Y n ω)
  · exact hlim.mono fun ω hω => (f.continuous.tendsto (X ω)).comp hω

/-- Centered Gaussian heads, with convergent variances, give a centered
Gaussian limit. Degenerate projections are allowed. -/
theorem scalar_limit {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0} {s : ℝ≥0}
    (hx : Measurable X) (hy : ∀ n, Measurable (Y n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)))
    (hlaw : ∀ n, P.map (Y n) = gaussianReal 0 (v n))
    (hv : Tendsto v atTop (𝓝 s)) :
    P.map X = gaussianReal 0 s := by
  apply Measure.ext_of_charFun
  funext t
  have hc : Continuous (fun q : ℝ≥0 => charFun (gaussianReal 0 q) t) := by
    simp only [charFun_gaussianReal]
    fun_prop
  have h := scalar_char_limit hx hy hlim t
  simp_rw [hlaw] at h
  exact tendsto_nhds_unique h ((hc.tendsto s).comp hv)

/-- Countable translation criterion. The sampler need only intertwine each
shift almost surely. No product decomposition of the output is assumed. -/
theorem support_of_shifts [BorelSpace D] [ContinuousAdd D]
    {X : Ω → D} (hx : Measurable X)
    (v : ℕ → D) (hd : DenseRange v) (shift : ℕ → Ω → Ω)
    (hshift : ∀ n, Measure.QuasiMeasurePreserving (shift n) P P)
    (hadd : ∀ n, ∀ᵐ ω ∂P, X (shift n ω) = X ω + v n) :
    (P.map X).IsOpenPosMeasure := by
  refine ⟨fun U ho hu hnull => ?_⟩
  rw [Measure.map_apply hx ho.measurableSet] at hnull
  have havoid : ∀ᵐ ω ∂P, X ω ∉ U := measure_eq_zero_iff_ae_notMem.mp hnull
  have hall : ∀ᵐ ω ∂P, ∀ n, X ω + v n ∉ U := by
    refine ae_all_iff.mpr fun n => ?_
    have hs : ∀ᵐ ω ∂P, X (shift n ω) ∉ U := (hshift n).ae havoid
    refine (hs.and (hadd n)).mono fun ω h => ?_
    rw [← h.2]
    exact h.1
  obtain ⟨ω, hω⟩ := hall.exists
  obtain ⟨y, hy⟩ := hu
  let V := (fun z : D => X ω + z) ⁻¹' U
  have htranslate : Continuous (fun z : D => X ω + z) :=
    continuous_const.add continuous_id
  have hv : IsOpen V := ho.preimage htranslate
  have hmem : -X ω + y ∈ V := by
    change X ω + (-X ω + y) ∈ U
    simpa only [← add_assoc, add_neg_cancel, zero_add] using hy
  obtain ⟨_, hz, n, rfl⟩ := mem_closure_iff.mp (hd _) V hv hmem
  exact hω n hz

/-- Inputs about finite truncations and shifts of the driving sampler.
The infinite output is not assumed to be Gaussian or to have full support. -/
structure Heads (P : Measure Ω) (D : Type*) [TopologicalSpace D] [MeasurableSpace D]
    [AddCommGroup D] [Module ℝ D] where
  sample : Ω → D
  head : ℕ → Ω → D
  measurable : Measurable sample
  headMeasurable : ∀ n, Measurable (head n)
  converges : ∀ᵐ ω ∂P, Tendsto (fun n => head n ω) atTop (𝓝 (sample ω))
  variance : StrongDual ℝ D → ℕ → ℝ≥0
  totalVariance : StrongDual ℝ D → ℝ≥0
  finiteLaw : ∀ L : StrongDual ℝ D, ∀ n,
    P.map (fun ω => L (head n ω)) = gaussianReal 0 (variance L n)
  varianceLimit : ∀ L, Tendsto (variance L) atTop (𝓝 (totalVariance L))
  directions : ℕ → D
  dense : DenseRange directions
  shift : ℕ → Ω → Ω
  nonsingular : ∀ n, Measure.QuasiMeasurePreserving (shift n) P P
  translates : ∀ n, ∀ᵐ ω ∂P, sample (shift n ω) = sample ω + directions n

variable [BorelSpace D]

theorem Heads.projection (H : Heads P D) (L : StrongDual ℝ D) :
    (P.map H.sample).map L = gaussianReal 0 (H.totalVariance L) := by
  rw [Measure.map_map L.continuous.measurable H.measurable]
  refine scalar_limit (Y := fun n ω => L (H.head n ω))
    (L.continuous.measurable.comp H.measurable)
    (fun n => L.continuous.measurable.comp (H.headMeasurable n)) ?_
    (H.finiteLaw L) (H.varianceLimit L)
  exact H.converges.mono fun ω hω => (L.continuous.tendsto (H.sample ω)).comp hω

/-- The resulting measure is the pushforward of the supplied sampler. -/
def ofHeads [ContinuousAdd D] (H : Heads P D) : FixedLaw D where
  μ := P.map H.sample
  prob := Measure.isProbabilityMeasure_map H.measurable.aemeasurable
  borel := inferInstance
  gaussian := isGaussian_of_map_eq_gaussianReal fun L =>
    ⟨0, H.totalVariance L, H.projection L⟩
  centered L := by
    have h : (∫ x, x ∂((P.map H.sample).map L)) = 0 := by
      rw [H.projection L, integral_id_gaussianReal]
    rw [integral_map_of_stronglyMeasurable L.continuous.measurable
      measurable_id'.stronglyMeasurable] at h
    exact h
  support := support_of_shifts H.measurable H.directions H.dense H.shift
    H.nonsingular H.translates

end Sampler
end FixedLaw
end MMSMPhysical
end
