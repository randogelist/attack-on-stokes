import Spine.Bridges.EuclideanHeatPairing
import Spine.Bridges.ProjectedDensity
namespace AttackOnStokes.Bridges.EuclideanHeat
open MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval Topology ContDiff Real SchwartzMap TemperedDistribution
noncomputable section
open EuclideanSobolev FourierTrace
variable {d : ℕ}

def smoothData (s : ℝ) : Set (spaceH d) :=
  {v | ∃ b : Spectrum d, ∀ i, (fun k => coefficients (euclidean d) s v k i) =ᵐ[volume] (b.val i)}

theorem annular_smoothData (s : ℝ) : EuclideanDensity.physicalCore (d:=d) s ⊆ smoothData s := by
  rintro v ⟨g,hcoeff,hg⟩
  let c (i : Fin d) (k : Space d) := g k i
  have hc (i : Fin d) : Continuous (c i) := (EuclideanSpace.proj i : Velocity d →L[ℂ] ℂ).continuous.comp hg.1.continuous
  have hx (i : Fin d) : HasCompactSupport (c i) := hg.2.1.comp_left (g:=fun v : Velocity d => v i) (by simp)
  have hl (i : Fin d) : MemLp (c i) 2 volume := (hc i).memLp_of_hasCompactSupport (hx i)
  let a (i : Fin d) : Scalar d := (hl i).toLp (c i)
  have cal (i : Fin d) : (a i : Space d → ℂ) =ᵐ[volume] c i := (hl i).coeFn_toLp
  have allv : AllOrders a := by
    intro m i
    let w := fun k : Space d => (weight k)^((m:ℝ)/2)
    have hw : Continuous w := by
      exact (show Continuous (weight (d:=d)) by unfold weight; fun_prop).rpow_const (fun k => Or.inl (weight_pos k).ne')
    have hm : MemLp (fun k => (w k : ℂ)*c i k) 2 volume :=
      ((Complex.continuous_ofReal.comp hw).mul (hc i)).memLp_of_hasCompactSupport ((hx i).mul_left)
    refine (memLp_congr_ae ?_).mp hm; filter_upwards [cal i] with k hk
    unfold level; rw [hk]; rfl
  refine ⟨⟨a,allv⟩,fun i => ?_⟩
  filter_upwards [hcoeff,cal i] with k h h'
  rw [h]; exact h'.symm

theorem data_dense (hd : 0 < d) (s : ℝ) : Dense (smoothData (d:=d) s) :=
  (EuclideanDensity.physical_dense hd s).mono (annular_smoothData s)

abbrev Inputs (d : ℕ) (T : ℝ) := spaceH d × EuclideanGraph.F d T

def observe {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin d) (φ : 𝓢(Space d,ℂ)) :
    Inputs d T →L[ℝ] ℂ := (readTest (s-1) i φ).comp ((StokesSpectrum.J (euclidean d)).comp (EuclideanGraph.evaluation d hT hν t ht))

def Represents {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) (af : Inputs d T) (U : Fin d → Z d → ℂ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (U i)) ∧ ∀ t (ht : t ∈ Icc 0 T) i (φ : 𝓢(Space d,ℂ)),
    Integrable (fun x => φ x * U i (t,x)) ∧ observe hT hν s t ht i φ af = ∫ x, φ x * U i (t,x)

def regularInputs {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) : Submodule ℝ (Inputs d T) where
  carrier := {af | ∃ U, Represents hT hν s af U}
  zero_mem' := by
    refine ⟨fun _ _ => 0,fun _ => contDiff_const,?_⟩
    intro t ht i φ; simp
  add_mem' := by
    rintro a b ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    refine ⟨fun i z => u i z + v i z,fun i => (hu i).add (hv i),?_⟩
    intro t ht i φ
    obtain ⟨h1,h2⟩ := hu' t ht i φ
    obtain ⟨h3,h4⟩ := hv' t ht i φ
    simp only [mul_add,map_add,h2,h4,integral_add h1 h3]
    exact ⟨h1.add h3,True.intro⟩
  smul_mem' := by
    rintro c a ⟨u,hu,hu'⟩
    refine ⟨fun i z => (c:ℂ)*u i z,fun i => contDiff_const.mul (hu i),?_⟩
    intro t ht i φ
    obtain ⟨h1,h2⟩ := hu' t ht i φ
    simpa only [mul_left_comm (φ _) (c:ℂ),map_smul,h2,integral_const_mul] using
      (show Integrable (fun x => (c : ℂ)*(φ x*u i (t,x))) ∧ (c : ℝ) • (∫ x, φ x * u i (t,x)) = (c:ℂ)*(∫ x, φ x*u i (t,x)) from ⟨h1.const_mul _,rfl⟩)

theorem integrable_test {w : Space d → ℂ} (hw : Continuous w) {C : ℝ} (hC : ∀ x, ‖w x‖ ≤ C) (φ : 𝓢(Space d,ℂ)) :
    Integrable (fun x => φ x * w x) := by
  apply (φ.integrable.norm.mul_const C).mono' (φ.continuous.mul hw).aestronglyMeasurable
  filter_upwards with x
  change ‖φ x * w x‖ ≤ _
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem initial_regular {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) {a : spaceH d} (ha : a ∈ smoothData s) :
    (a,0) ∈ regularInputs hT hν s := by
  obtain ⟨b,hb⟩ := ha
  refine ⟨fun i => heatExtension ν (b.val i),fun i => heatExtension_smooth ν _ (spectrum_moments b i),?_⟩
  intro t ht i φ
  have mom := spectrum_moments b i
  obtain ⟨C,hC⟩ := extension_bound ν mom
  refine ⟨integrable_test ((heatExtension_smooth ν _ mom).continuous.comp (continuous_const.prodMk continuous_id)) (fun x => hC (t,x)) φ,?_⟩
  change readTest (s-1) i φ (StokesSpectrum.J (euclidean d) (EuclideanGraph.evaluation d hT hν t ht (a,0))) = _
  rw [EuclideanGraph.duhamel]
  have zeroForce : (∫ r in 0..t, StokesHeat.heat (euclidean d) true (ν*(t-r)) ((0 : EuclideanGraph.F d T) r)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    have hz := Lp.coeFn_zero (spaceH d) 2 (volume.restrict (Icc 0 T))
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) hz] with r hr
    rw [hr]; simp
  rw [zeroForce,add_zero]
  have hr : (fun k => coefficients (euclidean d) (s-1) (StokesSpectrum.J (euclidean d) a) k i) =ᵐ[volume] (b.val i) := by
    filter_upwards [raw_lower s a,hb i] with k h h'; rw [h,h']
  rw [read_heat (s-1) ν t hν.le ht.1 i φ _ hr mom.integrable]
  apply integral_congr_ae; filter_upwards with x
  rw [heatExtension_forward ν hν.le _ (t,x) ht.1]


theorem forced_test_integrable {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    {b : Space d → ℂ} (hb : Moments b) (φ : 𝓢(Space d,ℂ)) : Integrable (fun x => φ x * forcedExtension ν g b (t,x)) := by
  obtain ⟨C,hC⟩ := extension_bound ν hb
  apply integrable_test ((forcedExtension_smooth ν g hg b hb).continuous.comp (continuous_const.prodMk continuous_id)) (C:=∫ r in Ioc 0 t, ‖g r‖*C)
  intro x
  change ‖forcedExtension ν g b (t,x)‖ ≤ _
  rw [forced_forward_extension ν hν g b t ht x,intervalIntegral.integral_of_le ht]
  apply norm_integral_le_of_norm_le ((hg.continuous.norm.mul continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  filter_upwards with r
  change ‖g r • heatExtension ν b (t-r,x)‖ ≤ _
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

theorem tensor_regular {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ)
    (a : spaceH d) (ha : a ∈ smoothData (s-1)) (l : StokesTensor.F ℝ T) (hl : l ∈ StokesTensor.timeCore T) :
    (0,StokesTensor.tensor T a l) ∈ regularInputs hT hν s := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨g,hlg,_,hg⟩ := hl
  refine ⟨fun i => forcedExtension ν g (b.val i),fun i => forcedExtension_smooth ν g hg _ (spectrum_moments b i),?_⟩
  intro t ht i φ
  have mom := spectrum_moments b i
  refine ⟨forced_test_integrable hν.le ht.1 g hg mom φ,?_⟩
  let M := euclidean d
  let E (r : ℝ) := StokesHeat.heat M true (ν*(t-r))
  let L := readTest (s-1) i φ
  change L (StokesSpectrum.J M (EuclideanGraph.evaluation d hT hν t ht (0,StokesTensor.tensor T a l))) = _
  rw [EuclideanGraph.duhamel,map_zero,map_zero,zero_add]
  have sub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have he : (∫ r in 0..t, E r (StokesTensor.tensor T a l r)) = ∫ r in 0..t, g r • E r a := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have h := (StokesTensor.tensor_ae T a l).and hlg
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) h] with r hr
    rw [hr.1,hr.2,map_smul]
  change L (∫ r in 0..t, E r (StokesTensor.tensor T a l r)) = _
  have hc : ContinuousOn (fun r => E r a) (Icc 0 t) :=
    (heat_continuousOn ν hν.le a).comp (continuous_const.sub continuous_id).continuousOn (fun r hr => sub_nonneg.mpr hr.2)
  have hi : IntervalIntegrable (fun r => g r • E r a) volume 0 t := (hg.continuous.continuousOn.smul hc).intervalIntegrable_of_Icc ht.1
  change L (∫ r in 0..t, E r (StokesTensor.tensor T a l r)) = ∫ x, φ x * forcedExtension ν g (b.val i) (t,x)
  rw [he,← L.intervalIntegral_comp_comm hi,← forced_pairing ν t hν.le ht.1 g hg.continuous mom φ]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  change L (g r • E r a) = g r • _
  rw [map_smul]; congr 1
  change readTest (s-1) i φ (StokesHeat.heat M true (ν*(t-r)) a) = _
  rw [read_heat (s-1) ν (t-r) hν.le (sub_nonneg.mpr hr.2) i φ a (hb i) mom.integrable]
  apply integral_congr_ae; filter_upwards with x
  rw [heatExtension_forward ν hν.le _ (t-r,x) (sub_nonneg.mpr hr.2)]

def smoothForcing (d : ℕ) (T s : ℝ) := StokesTensor.span T (EuclideanDensity.physicalCore (d:=d) (s-1))

theorem regular_pair {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ)
    {a : spaceH d} (ha : a ∈ smoothData s) {f : EuclideanGraph.F d T} (hf : f ∈ smoothForcing d T s) :
    (a,f) ∈ regularInputs hT hν s := by
  let R := regularInputs (d:=d) hT hν s
  have incl : smoothForcing d T s ≤ R.comap (LinearMap.inr ℝ (spaceH d) (EuclideanGraph.F d T)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,hl,v,hv,rfl⟩
    exact tensor_regular hT hν s v (annular_smoothData (s-1) hv) l hl
  have h := R.add_mem (initial_regular hT hν s ha) (show (0,f) ∈ R from incl hf)
  simpa only [Prod.mk_add_mk,zero_add,add_zero] using h


#print axioms regular_pair

end
end AttackOnStokes.Bridges.EuclideanHeat
