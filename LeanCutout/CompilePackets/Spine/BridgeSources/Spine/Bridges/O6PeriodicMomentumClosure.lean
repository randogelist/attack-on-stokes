import Spine.Bridges.O6PeriodicTestPolynomial
import Spine.Bridges.O3WindowWorkConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# O6: physical periodic momentum closure on a globally reached graph

The test-polynomial module supplies the literal separated transverse
expansion and uniform first-jet approximation. Use the already
registered O3 energy-space jet estimate, with the O6 spatial witness
instead of an assumed LHPath. The initial term is retained.

All statements here concern the same physical datum, same canonical
trace and same raw and derivative representatives. Fixed-law nonlinear
tightness and the Euclidean realization remain open. This is a
candidate source, not a native work-pass or final certification.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace AttackOnStokes.Bridges.O6PeriodicMomentumClosure

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal ContDiff Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath
open O6PeriodicTestJets O6PeriodicEnergyReadout O6PeriodicSpatialWitness
open O6PeriodicMomentumModes
open O3WindowWorkConvergence (jetDensity jet_integrable jet_bound)
open O3SerrinHolder (N norm_two_sq integral_product)
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (q : ℕ)
local notation "d" => (q+2)
local notation "G" => FourierTrace.periodic d true
local notation "M" => D3_QFB.EnergyPath.periodic d
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "X" => UnitAddTorus (Fin d)
local notation "V" => Vec d
local notation "s" => ((q:ℝ)/2)
local notation "Test" => (ℝ → X → V)

private instance physicalProbability : IsProbabilityMeasure M.μ := by
  change IsProbabilityMeasure (volume : Measure X)
  infer_instance

variable {ν : ℝ} (hν : 0<ν) (x : H G) (a : E)
variable (R : SpatialReadout q hν x a)

def W (φ : Test) (t : ℝ) : ℝ :=
  O2PeriodicScalarMomentum.momentumSlice ν R.raw R.grad φ t

def residual (T : ℝ) (φ : Test) : ℝ :=
  (∫ t in Icc 0 T, W q hν x a R φ t) +
    ∫ y, ⟪a y,φ 0 y⟫_ℝ ∂M.μ

def majorant (t : ℝ) : ℝ :=
  (1+(d:ℝ))*‖a‖^2+1+ν*(dissip M R.grad t+(d:ℝ))

theorem majorant_integrable (T : ℝ) (hT : 0≤T) :
    IntegrableOn (majorant q hν x a R) (Icc 0 T) := by
  have H := (R.finiteDissipation T hT).const_mul ν
  have C : IntegrableOn (fun _ : ℝ => (1+(d:ℝ))*‖a‖^2+1+ν*(d:ℝ))
      (Icc 0 T) := integrableOn_const (by simp)
  apply (C.add H).congr
  exact ae_of_all _ (fun t => by unfold majorant; ring)

theorem majorant_nonneg (t : ℝ) : 0≤majorant q hν x a R t := by
  have hd : 0≤dissip M R.grad t :=
    integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold majorant
  positivity

theorem raw_energy_le (t : ℝ) (ht : 0≤t) :
    (∫ y,‖R.raw t y‖^2 ∂M.μ) ≤ ‖a‖^2 := by
  have e : (∫ y,‖R.raw t y‖^2 ∂M.μ)=‖physicalTrace q hν x t‖^2 := by
    rw [O2PeriodicKineticCalibration.norm_sq_physical]
    apply integral_congr_ae
    filter_upwards [R.rawRep t] with y hy
    rw [← hy]
  rw [e]
  have h := R.balance 0 t le_rfl ht
  rw [R.initial] at h
  have hd : 0≤∫ r in Icc 0 t,dissip M R.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [h,mul_nonneg (show 0≤2*ν by positivity) hd]

private theorem raw_mem (t : ℝ) : MemLp (R.raw t) 2 M.μ :=
  (Lp.memLp (physicalTrace q hν x t)).congr (R.rawRep t)

private theorem continuous_mem (f : X → V) (hf : Continuous f) :
    MemLp f 2 M.μ :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar probability makes a uniform bound a bound on the actual
physical L² norm. -/
theorem N_of_uniform (f : X → V) (e : ℝ) (he : 0≤e)
    (bound : ∀ y, ‖f y‖≤e) :
    N M.μ 2 f≤e := by
  have h := eLpNorm_le_of_ae_bound (μ:=M.μ) (p:=2)
    (ae_of_all _ bound)
  have h' : eLpNorm f 2 M.μ≤ENNReal.ofReal e := by simpa using h
  unfold N
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h').trans_eq
    (ENNReal.toReal_ofReal he)

theorem jet_slice_mem (φ : Test) (hf : SmoothFamily d φ)
    (i : Option (Fin d)) (t : ℝ) :
    MemLp (jet d i φ t) 2 M.μ :=
  continuous_mem q _ (test_continuous d _
    (slice_test d _ (jet_smooth d φ hf i) t))

/-- Uniform bound for all actual first jets on the compact slab. -/
theorem common_jet_cap (φ : Test) (hf : SmoothFamily d φ) (T : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc 0 T,∀ i : Option (Fin d),∀ y : X,
      ‖jet d i φ t y‖≤C := by
  have H (i : Option (Fin d)) :
      ∃ c : ℝ, 0≤c ∧ ∀ t∈Icc 0 T,∀ y : X, ‖jet d i φ t y‖≤c := by
    obtain ⟨c,hc⟩ :=
      ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod
        (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn
          (joint_continuous d _ (jet_smooth d φ hf i)).continuousOn
    exact ⟨max c 0,le_max_right _ _,fun t ht y =>
      (hc (show (t,y)∈Icc (0:ℝ) T ×ˢ univ from ⟨ht,mem_univ _⟩)).trans
        (le_max_left _ _)⟩
  choose c hn hb using H
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _ => hn i),?_⟩
  intro t ht i y
  exact (hb i t ht y).trans
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))

theorem work_spatial_integrable (φ : Test) (hf : SmoothFamily d φ)
    (t : ℝ) (hg : ∀ i,MemLp (R.grad t i) 2 M.μ) :
    Integrable (jetDensity ν (R.raw t) (jet d none φ t) (R.grad t)
      (fun i => jet d (some i) φ t)) M.μ := by
  have H (i : Fin d) : ∃ c : ℝ, 0≤c ∧ ∀ y : X,‖jet d (some i) φ t y‖≤c := by
    obtain ⟨c,hc⟩ := (isCompact_univ : IsCompact (univ : Set X))
      .exists_bound_of_continuousOn
        (test_continuous d _ (slice_test d _ (jet_smooth d φ hf (some i)) t)).continuousOn
    exact ⟨max c 0,le_max_right _ _,fun y => (hc y (mem_univ y)).trans (le_max_left _ _)⟩
  choose c hn hb using H
  let C : ℝ := ∑ i,c i
  exact jet_integrable M.μ ν _ _ _ _ (raw_mem q hν x a R t)
    (jet_slice_mem q φ hf none t) hg
    (fun i => jet_slice_mem q φ hf (some i) t)
    (Finset.sum_nonneg (fun i _ => hn i))
    (fun i y => (hb i y).trans
      (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)))

private theorem measurable_sum_aux {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {ι : Type*} (S : Finset ι) (f : ι → A → ℝ)
    (hf : ∀ i∈S,AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z => ∑ i∈S,f i z) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem work_measurable (φ : Test) (hf : SmoothFamily d φ) :
    AEStronglyMeasurable (W q hν x a R φ) (volume.restrict (Ici 0)) := by
  let μ := (volume.restrict (Ici (0:ℝ))).prod M.μ
  have hu : AEStronglyMeasurable (fun z : ℝ × X => R.raw z.1 z.2) μ := R.rawMeas
  have hj (i : Option (Fin d)) :
      AEStronglyMeasurable (fun z : ℝ × X => jet d i φ z.1 z.2) μ :=
    (joint_continuous d _ (jet_smooth d φ hf i)).aestronglyMeasurable
  have hA := hu.inner (hj none)
  have hB (i : Fin d) : AEStronglyMeasurable
      (fun z : ℝ × X => R.raw z.1 z.2 i *
        ⟪R.raw z.1 z.2,jet d (some i) φ z.1 z.2⟫_ℝ) μ :=
    ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hu).mul
      (hu.inner (hj (some i)))
  have hC (i : Fin d) : AEStronglyMeasurable
      (fun z : ℝ × X => ⟪R.grad z.1 i z.2,jet d (some i) φ z.1 z.2⟫_ℝ) μ :=
    (R.gradMeas i).inner (hj (some i))
  have hm := (hA.add (measurable_sum_aux μ Finset.univ _ (fun i _ => hB i))).sub
    ((measurable_sum_aux μ Finset.univ _ (fun i _ => hC i)).const_mul ν)
  exact hm.integral_prod_right'

/-- The noncircular O3 jet bound applies to the actual spatial
readout before its weak momentum equation has been proved. -/
theorem work_bound (φ : Test) (hf : SmoothFamily d φ)
    (t : ℝ) (ht : 0≤t) (hg : ∀ i,MemLp (R.grad t i) 2 M.μ)
    (e : ℝ) (he : 0≤e) (bound : ∀ i : Option (Fin d),∀ y : X, ‖jet d i φ t y‖≤e) :
    ‖W q hν x a R φ t‖≤e*majorant q hν x a R t := by
  have H := jet_bound M.μ ν hν.le (R.raw t) (jet d none φ t)
    (R.grad t) (fun i => jet d (some i) φ t)
    (raw_mem q hν x a R t) (jet_slice_mem q φ hf none t) hg
    (fun i => jet_slice_mem q φ hf (some i) t) he
    (N_of_uniform q _ e he (bound none))
    (fun i => N_of_uniform q _ e he (bound (some i)))
    (fun i => bound (some i))
  apply H.trans
  unfold majorant
  apply mul_le_mul_of_nonneg_left _ he
  linarith only [mul_le_mul_of_nonneg_left (raw_energy_le q hν x a R t ht)
    (show 0≤1+(d:ℝ) by positivity)]

theorem work_integrable (φ : Test) (hf : SmoothFamily d φ) (T : ℝ) (hT : 0≤T) :
    IntegrableOn (W q hν x a R φ) (Icc 0 T) := by
  obtain ⟨C,hC,hb⟩ := common_jet_cap q φ hf T
  have sub : Icc (0:ℝ) T⊆Ici 0 := fun _ h => h.1
  apply ((majorant_integrable q hν x a R T hT).const_mul C).mono'
    ((work_measurable q hν x a R φ hf).mono_measure
      (Measure.restrict_mono sub le_rfl))
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    R.gradient.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))] with t ht hg
  exact work_bound q hν x a R φ hf t ht.1 hg.1 C hC (hb t ht)

theorem initial_integrable (φ : Test) (hf : SmoothFamily d φ) :
    Integrable (fun y => ⟪a y,φ 0 y⟫_ℝ) M.μ := by
  have hp := continuous_mem q _ (test_continuous d _ (slice_test d φ hf 0))
  have H := (integral_product M.μ (Lp.memLp a) hp).1
  exact H.mono' ((Lp.memLp a).aestronglyMeasurable.inner hp.aestronglyMeasurable)
    (ae_of_all _ (fun y => norm_inner_le_norm _ _))

/-- Time and space differentiation commute with a finite sum of
smooth test families. -/
theorem jet_sum {ι : Type*} (S : Finset ι) (φ : ι → Test)
    (hf : ∀ i∈S,SmoothFamily d (φ i))
    (dir : Option (Fin d)) (t : ℝ) (y : X) :
    jet d dir (fun r z => ∑ j∈S,φ j r z) t y =
      ∑ j∈S,jet d dir (φ j) t y := by
  cases dir with
  | none =>
    have H (j : ι) (hj : j∈S) :
        HasDerivAt (fun r => φ j r y) (jet d none (φ j) t y) t := by
      have h := (hf j hj y).comp
        (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
      have hs : ContDiff ℝ ∞ (fun r => φ j r y) := by
        simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using h
      exact (hs.differentiable (by simp) t).hasDerivAt
    exact (HasDerivAt.fun_sum H).deriv
  | some i =>
    have H (j : ι) (hj : j∈S) :
        HasDerivAt (fun r : ℝ => φ j t
          (M.translate y (r • EuclideanSpace.single i 1)))
          (jet d (some i) (φ j) t y) 0 :=
      ((((hf j hj y).comp
        (contDiff_const.prodMk (contDiff_id.smul contDiff_const)))).differentiable
          (by simp) 0).hasDerivAt
    exact (HasDerivAt.fun_sum H).deriv

theorem smooth_sum {ι : Type*} (S : Finset ι) (φ : ι → Test)
    (hf : ∀ i∈S,SmoothFamily d (φ i)) :
    SmoothFamily d (fun t y => ∑ i∈S,φ i t y) := by
  intro y
  exact ContDiff.sum (fun i hi => hf i hi y)

/-- The physical residual is linear in the test. This is proved
without assuming the weak equation for the limit trajectory. -/
theorem residual_sum {ι : Type*} (S : Finset ι) (φ : ι → Test)
    (hf : ∀ i∈S,SmoothFamily d (φ i)) (T : ℝ) (hT : 0≤T) :
    residual q hν x a R T (fun t y => ∑ i∈S,φ i t y) =
      ∑ i∈S,residual q hν x a R T (φ i) := by
  classical
  have hw : W q hν x a R (fun t y => ∑ i∈S,φ i t y) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => ∑ i∈S,W q hν x a R (φ i) t := by
    filter_upwards [R.gradient.filter_mono (ae_mono (Measure.restrict_mono
      (show Icc (0:ℝ) T⊆Ici 0 from fun _ h => h.1) le_rfl))] with t hg
    change (∫ y,jetDensity ν (R.raw t) (jet d none (fun r z => ∑ i∈S,φ i r z) t)
      (R.grad t) (fun j => jet d (some j) (fun r z => ∑ i∈S,φ i r z) t) y ∂M.μ) =
      ∑ i∈S, ∫ y,jetDensity ν (R.raw t) (jet d none (φ i) t)
        (R.grad t) (fun j => jet d (some j) (φ i) t) y ∂M.μ
    rw [← integral_finsetSum S (fun i hi => work_spatial_integrable q hν x a R
      (φ i) (hf i hi) t hg.1)]
    apply integral_congr
    intro y
    simp only [jetDensity,jet_sum q S φ hf,inner_sum,mul_sum,Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=S),
      Finset.sum_comm (s:=Finset.univ) (t:=S)]
    ring
  unfold residual
  rw [integral_congr_ae hw,integral_finsetSum S
    (fun i hi => work_integrable q hν x a R (φ i) (hf i hi) T hT)]
  rw [Finset.sum_add_distrib,← integral_finsetSum S
    (fun i hi => initial_integrable q a (φ i) (hf i hi))]
  congr 1
  apply integral_congr
  intro y
  simp [inner_sum]

/-- Difference of two actual smooth tests: linearity of the first
jets and integrability of the spatial momentum densities. -/
theorem residual_sub (φ ψ : Test) (hf : SmoothFamily d φ) (hg : SmoothFamily d ψ)
    (T : ℝ) (hT : 0≤T) :
    residual q hν x a R T (fun t y => φ t y-ψ t y) =
      residual q hν x a R T φ-residual q hν x a R T ψ := by
  have jet_sub (i : Option (Fin d)) (t : ℝ) (y : X) :
      jet d i (fun r z => φ r z-ψ r z) t y=jet d i φ t y-jet d i ψ t y := by
    cases i with
    | none =>
      have H (f : Test) (hh : SmoothFamily d f) :
          HasDerivAt (fun r => f r y) (jet d none f t y) t := by
        have h := (hh y).comp (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
        have hs : ContDiff ℝ ∞ (fun r => f r y) := by
          simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using h
        exact (hs.differentiable (by simp) t).hasDerivAt
      exact ((H φ hf).sub (H ψ hg)).deriv
    | some j =>
      have H (f : Test) (hh : SmoothFamily d f) :
          HasDerivAt (fun r : ℝ => f t
            (M.translate y (r • EuclideanSpace.single j 1))) (jet d (some j) f t y) 0 :=
        ((((hh y).comp (contDiff_const.prodMk
          (contDiff_id.smul contDiff_const)))).differentiable (by simp) 0).hasDerivAt
      exact ((H φ hf).sub (H ψ hg)).deriv
  have hw : W q hν x a R (fun t y => φ t y-ψ t y) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => W q hν x a R φ t-W q hν x a R ψ t := by
    filter_upwards [R.gradient.filter_mono (ae_mono (Measure.restrict_mono
      (show Icc (0:ℝ) T⊆Ici 0 from fun _ h => h.1) le_rfl))] with t hgrad
    change (∫ y,jetDensity ν (R.raw t) (jet d none (fun r z => φ r z-ψ r z) t)
      (R.grad t) (fun i => jet d (some i) (fun r z => φ r z-ψ r z) t) y ∂M.μ)=_
    change _ = (∫ y,jetDensity ν (R.raw t) (jet d none φ t) (R.grad t)
      (fun i => jet d (some i) φ t) y ∂M.μ) -
      (∫ y,jetDensity ν (R.raw t) (jet d none ψ t) (R.grad t)
        (fun i => jet d (some i) ψ t) y ∂M.μ)
    rw [← integral_sub (work_spatial_integrable q hν x a R φ hf t hgrad.1)
      (work_spatial_integrable q hν x a R ψ hg t hgrad.1)]
    apply integral_congr
    intro y
    simp only [jetDensity,jet_sub,inner_sub_right,mul_sub,Finset.sum_sub_distrib]
    ring
  unfold residual
  rw [integral_congr_ae hw,integral_sub
    (work_integrable q hν x a R φ hf T hT) (work_integrable q hν x a R ψ hg T hT)]
  simp_rw [inner_sub_right]
  rw [integral_sub (initial_integrable q hν x a R φ hf)
    (initial_integrable q hν x a R ψ hg)]
  ring

/-- Uniform test-jet control gives a quantitative bound on the whole
finite-window residual, including the original initial boundary. -/
theorem residual_bound (φ : Test) (hf : SmoothFamily d φ)
    (T : ℝ) (hT : 0≤T) (e : ℝ) (he : 0≤e)
    (value : ∀ y,‖φ 0 y‖≤e)
    (bound : ∀ t∈Icc 0 T,∀ i : Option (Fin d),∀ y : X,‖jet d i φ t y‖≤e) :
    ‖residual q hν x a R T φ‖≤
      e*((∫ t in Icc 0 T,majorant q hν x a R t)+‖a‖^2+1) := by
  have H := norm_integral_le_of_norm_le
    ((majorant_integrable q hν x a R T hT).const_mul e)
    (show ∀ᵐ t ∂volume.restrict (Icc 0 T),‖W q hν x a R φ t‖≤
      e*majorant q hν x a R t from by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        R.gradient.filter_mono (ae_mono (Measure.restrict_mono
          (show Icc (0:ℝ) T⊆Ici 0 from fun _ h => h.1) le_rfl))] with t ht hg
      exact work_bound q hν x a R φ hf t ht.1 hg.1 e he (bound t ht))
  rw [integral_const_mul] at H
  have hA := norm_integral_le_of_norm_le
    ((((Lp.memLp a).integrable_norm_pow (p:=2) (by decide)).add
      (integrable_const 1)).const_mul e)
    (show ∀ᵐ y ∂M.μ,‖⟪a y,φ 0 y⟫_ℝ‖≤e*(‖a y‖^2+1) from by
      apply ae_of_all
      intro y
      apply (norm_inner_le_norm _ _).trans
      have h := mul_le_mul_of_nonneg_left (value y) (norm_nonneg (a y))
      have h' : ‖a y‖≤‖a y‖^2+1 := by nlinarith [sq_nonneg (‖a y‖-1/2)]
      exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h' he))
  rw [integral_const_mul,integral_add
    ((Lp.memLp a).integrable_norm_pow (p:=2) (by decide)) (integrable_const 1),
    ← O2PeriodicKineticCalibration.norm_sq_physical] at hA
  simp [integral_const,Measure.real_def] at hA
  exact (norm_add_le _ _).trans
    ((add_le_add H hA).trans_eq (by ring))

/-- All time support is retained. The time derivative of an
identically zero test on the open tail vanishes there as well. -/
theorem residual_halfline (φ : Test) (T : ℝ) (hT : 0≤T)
    (tail : ∀ t>T,∀ y,φ t y=0) :
    (∫ t in Ici 0,W q hν x a R φ t)+
      (∫ y,⟪a y,φ 0 y⟫_ℝ ∂M.μ)=residual q hν x a R T φ := by
  unfold residual
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
  intro t ht
  have htT : T<t := lt_of_not_ge (fun h => ht.2 ⟨ht.1,h⟩)
  have hdt (y : X) : deriv (fun r => φ r y) t=0 := by
    have H : (fun r => φ r y) =ᶠ[𝓝 t] fun _ => 0 :=
      (Ioi_mem_nhds htT).mono (fun r hr => tail r hr y)
    rw [H.deriv_eq]
    simp
  have hdx (i : Fin d) (y : X) : dx M (φ t) i y=0 := by
    have H : φ t=(fun _ => 0) := funext (tail t htT)
    rw [H]
    simp [dx]
  unfold W O2PeriodicScalarMomentum.momentumSlice
  simp_rw [hdt,hdx,tail t htT]
  simp

/-- Once a test has a finite transverse expansion, the existing
modal theorem makes its full finite-window residual zero. -/
theorem polynomial_residual_zero
    (ha : Matches q s x a) (reach : GlobalReach q hν x)
    (φ : Test) (hφ : weakTest M φ) (S : Finset (Fin d → ℤ))
    (T : ℝ) (hT : 0≤T) (tail : ∀ t>T,∀ y,φ t y=0) :
    residual q hν x a R T (O6PeriodicTestPolynomial.polynomial d φ S)=0 := by
  let p := O6PeriodicTestPolynomial.polynomial d φ S
  let test (k : Fin d → ℤ) (b : Bool) (j : Fin d) :=
    O2PeriodicScalarMomentum.separatedTest d k
      (O6PeriodicTestPolynomial.transverseBasis d k j) b
      (O6PeriodicTestPolynomial.eta d φ k b j)
  have valid (k : Fin d → ℤ) (b : Bool) (j : Fin d) : weakTest M (test k b j) :=
    O2PeriodicScalarMomentum.separatedTest_valid d k
      (O6PeriodicTestPolynomial.transverseBasis d k j)
      (O6PeriodicTestPolynomial.transverseBasis_valid d k j) b
      (O6PeriodicTestPolynomial.eta d φ k b j)
      (O6PeriodicTestPolynomial.eta_smooth d φ hφ k b j)
      (O6PeriodicTestPolynomial.eta_compact d φ hφ k b j)
  have zero (k : Fin d → ℤ) (b : Bool) (j : Fin d) :
      residual q hν x a R T (test k b j)=0 := by
    rw [← residual_halfline q hν x a R (test k b j) T hT]
    · exact separated_momentum_of_globalReach q hν x a ha reach R k
        (O6PeriodicTestPolynomial.transverseBasis d k j)
        (O6PeriodicTestPolynomial.transverseBasis_valid d k j) b
        (O6PeriodicTestPolynomial.eta d φ k b j)
        (O6PeriodicTestPolynomial.eta_smooth d φ hφ k b j)
        (O6PeriodicTestPolynomial.eta_compact d φ hφ k b j)
    · intro t ht y
      have hc : coeff d (O6PeriodicTestPolynomial.component d φ j) t k=0 := by
        simp [coeff,O6PeriodicWeakSpatial.scalarCoeff,
          O6PeriodicTestPolynomial.component,UnitAddTorus.mFourierCoeff,tail t ht]
      cases b <;> simp [test,O2PeriodicScalarMomentum.separatedTest,
        O6PeriodicTestPolynomial.eta,O2PeriodicScalarMomentum.part,hc]
  have eq : p=(fun t y => ∑ k∈S,∑ b : Bool,∑ j : Fin d,test k b j t y) :=
    funext (fun t => funext (fun y =>
      O6PeriodicTestPolynomial.polynomial_separated d φ hφ S t y))
  change residual q hν x a R T p=0
  rw [eq,residual_sum q hν x a R S _ (fun k _ =>
    smooth_sum q Finset.univ _ (fun b _ =>
      smooth_sum q Finset.univ _ (fun j _ => (valid k b j).2.1))) T hT]
  apply Finset.sum_eq_zero
  intro k hk
  rw [residual_sum q hν x a R Finset.univ _ (fun b _ =>
    smooth_sum q Finset.univ _ (fun j _ => (valid k b j).2.1)) T hT]
  apply Finset.sum_eq_zero
  intro b hb
  rw [residual_sum q hν x a R Finset.univ _ (fun j _ =>
    (valid k b j).2.1) T hT]
  exact Finset.sum_eq_zero (fun j _ => zero k b j)

/-- Component errors control the Euclidean vector norm. A convenient
nonsharp factor d+1 avoids a square-root dimensional constant. -/
theorem component_bound (v : V) (e : ℝ) (he : 0≤e)
    (h : ∀ j,|v j|≤e) : ‖v‖≤((d:ℝ)+1)*e := by
  have eq : (∑ j : Fin d,v j • EuclideanSpace.single j 1)=v := by
    apply PiLp.ext
    intro i
    simp [PiLp.sum_apply,PiLp.smul_apply,EuclideanSpace.single_apply]
  rw [← eq]
  calc
    _ ≤ ∑ j : Fin d,‖v j • EuclideanSpace.single j (1:ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d,e := Finset.sum_le_sum (fun j _ => by
      simpa [norm_smul,Real.norm_eq_abs] using h j)
    _ ≤ _ := by simp; nlinarith

/-- Full physical weak momentum on the original half-line, conditional
only on the globally reached graph and its initial encoding.
The compact time window is selected from the actual original test. -/
theorem periodic_weak_momentum_of_reach
    (ha : Matches q s x a) (reach : GlobalReach q hν x) :
    weakEquation M ν a R.raw R.grad := by
  intro φ hφ
  obtain ⟨C,hC⟩ :=
    ((show IsCompact (tsupport (Function.uncurry φ)) from hφ.1)
      .image continuous_fst).bddAbove
  let T : ℝ := max 1 (C+1)
  have hT : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have tail : ∀ t>T,∀ y,φ t y=0 := by
    intro t ht y
    apply image_eq_zero_of_notMem_tsupport (f:=Function.uncurry φ) (x:=(t,y))
    intro hh
    have h := hC ⟨(t,y),hh,rfl⟩
    linarith [le_max_right (1:ℝ) (C+1)]
  let A := (∫ t in Icc 0 T,majorant q hν x a R t)+‖a‖^2+1
  have hA : 0<A := by
    have hh := integral_nonneg (μ:=volume.restrict (Icc 0 T))
      (majorant_nonneg q hν x a R)
    dsimp [A]
    nlinarith only [hh,sq_nonneg ‖a‖]
  have small (e : ℝ) (he : 0<e) : ‖residual q hν x a R T φ‖≤e*A := by
    let δ := e/((d:ℝ)+1)
    have hδ : 0<δ := div_pos he (by positivity)
    obtain ⟨S,_,_,approx⟩ := O6PeriodicTestPolynomial.polynomial_separated_approx
      d φ hφ T δ hδ
    let p := O6PeriodicTestPolynomial.polynomial d φ S
    have hp : SmoothFamily d p := O6PeriodicTestPolynomial.polynomial_smooth d φ S hφ
    have hz : residual q hν x a R T p=0 :=
      polynomial_residual_zero q hν x a R ha reach φ hφ S T hT.le tail
    have hd : SmoothFamily d (fun t y => φ t y-p t y) :=
      fun y => (hφ.2.1 y).sub (hp y)
    have jet_eq (i : Option (Fin d)) (t : ℝ) (y : X) :
        jet d i (fun r z => φ r z-p r z) t y =
          jet d i φ t y-jet d i p t y := by
      cases i with
      | none =>
        have H (f : Test) (hf : SmoothFamily d f) :
            HasDerivAt (fun r => f r y) (jet d none f t y) t := by
          have h := (hf y).comp
            (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
          have hs : ContDiff ℝ ∞ (fun r => f r y) := by
            simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using h
          exact (hs.differentiable (by simp) t).hasDerivAt
        exact ((H φ hφ.2.1).sub (H p hp)).deriv
      | some j =>
        have H (f : Test) (hf : SmoothFamily d f) :
            HasDerivAt (fun r : ℝ => f t
              (M.translate y (r • EuclideanSpace.single j 1))) (jet d (some j) f t y) 0 :=
          ((((hf y).comp (contDiff_const.prodMk
            (contDiff_id.smul contDiff_const)))).differentiable (by simp) 0).hasDerivAt
        exact ((H φ hφ.2.1).sub (H p hp)).deriv
    have scale : ((d:ℝ)+1)*δ=e := by dsimp [δ]; field_simp
    have bv (y : X) : ‖φ 0 y-p 0 y‖≤e := by
      rw [← scale]
      apply component_bound q _ δ hδ.le
      intro j
      rw [PiLp.sub_apply,abs_sub_comm]
      exact approx j none 0 ⟨le_rfl,hT.le⟩ y
    have bj (t : ℝ) (ht : t∈Icc 0 T) (i : Option (Fin d)) (y : X) :
        ‖jet d i (fun r z => φ r z-p r z) t y‖≤e := by
      rw [jet_eq,← scale]
      apply component_bound q _ δ hδ.le
      intro j
      rw [PiLp.sub_apply,abs_sub_comm]
      exact approx j (some i) t ht y
    have H := residual_bound q hν x a R _ hd T hT.le e he.le bv bj
    rw [residual_sub q hν x a R φ p hφ.2.1 hp T hT.le,hz,sub_zero] at H
    exact H
  have zero : residual q hν x a R T φ=0 := by
    by_contra hn
    have hp : 0<‖residual q hν x a R T φ‖ := norm_pos_iff.mpr hn
    have H := small (‖residual q hν x a R T φ‖/(2*A)) (by positivity)
    have eq : (‖residual q hν x a R T φ‖/(2*A))*A =
      ‖residual q hν x a R T φ‖/2 := by field_simp
    rw [eq] at H
    linarith
  change (∫ t in Ici 0,W q hν x a R φ t)+
    (∫ y,⟪a y,φ 0 y⟫_ℝ ∂M.μ)=0
  rw [residual_halfline q hν x a R φ T hT.le tail]
  exact zero

/-- Conditional global physical readout of the actual homogeneous
periodic graph. No extra momentum or action premise is supplied. -/
theorem periodic_LHPath_of_reach
    (ha : Matches q s x a) (reach : GlobalReach q hν x) :
    Nonempty (Witness M ν a (physicalTrace q hν x)) := by
  obtain ⟨R⟩ := spatialReadout_exists q hν x a ha reach
  exact ⟨SpatialReadout.toWitness q hν x R
    (periodic_weak_momentum_of_reach q hν x a R ha reach)⟩

section FixedLawReceiver

open WeakQFDimensional DimensionalGGHMMSM
open O6PrefixExhaustion O6PeriodicActionClosure

/-- Homogeneous periodic O6 receiver with the physical readout
constructed from global native reach. The fixed-law cofinal
tightness hypothesis remains explicit and is not proved here. -/
theorem O6_PERIODIC_PREFIX_OF_NATIVE_TIGHTNESS
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (datum : S → H G) (physicalDatum : S → E)
    (coeff : S → ModifiedNSE.Coeff d)
    (tower : ∀ a : S, ModifiedNSE.PeriodicGalerkinTower ν (coeff a))
    (initial : ∀ a k, O6PeriodicGraphLift.modeRead q true s k (datum a) =
      O6PeriodicModalEquation.vec (coeff a) k.val)
    (matching : ∀ a, Matches q s (datum a) (physicalDatum a))
    (tight : ∀ n, CofinalTight μ (budgets q coeff tower n)) :
    ∀ᵐ a ∂μ, ∃ p : D3_QFB.EnergyPath.LHPath M ν (physicalDatum a),
      ∀ n : ℕ, action M (torusSq d (q+1)) ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  apply O6_PERIODIC_PREFIX_OF_TOWER_TIGHTNESS q true hν datum coeff tower μ
    physicalDatum initial _ tight
  intro a reach
  obtain ⟨w⟩ := periodic_LHPath_of_reach q hν (datum a) (physicalDatum a)
    (matching a) reach
  refine ⟨⟨physicalTrace q hν (datum a),w⟩,?_⟩
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  exact (physicalTrace_action_eq q hν (datum a) (reach (horizon n) hn)).le

end FixedLawReceiver

#check @O6_PERIODIC_PREFIX_OF_NATIVE_TIGHTNESS

#check @periodic_weak_momentum_of_reach
#check @periodic_LHPath_of_reach

end
end AttackOnStokes.Bridges.O6PeriodicMomentumClosure
