import Spine.Bridges.WeakTime
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

namespace AttackOnStokes.Bridges.StokesGraph

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology

noncomputable section

abbrev TimeField (H : Type*) [NormedAddCommGroup H] (T : ℝ) := Lp H 2 (volume.restrict (Icc 0 T))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem contLp {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) : MemLp g 2 (volume.restrict (Icc 0 T)) :=
  (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

/-- The closed-interval test records the actual initial trace. -/
structure Test (T : ℝ) where
  φ : ℝ → ℝ
  smooth : ContDiff ℝ 1 φ
  terminal : φ T = 0

def moment {T : ℝ} (φ : ℝ → ℝ) (hφ : Continuous φ) : TimeField H T →L[ℝ] H :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := H)).lpPairing (volume.restrict (Icc 0 T)) 2 2 ((contLp hφ).toLp φ)

theorem moment_apply {T : ℝ} (hT : 0 ≤ T) (φ : ℝ → ℝ) (hφ : Continuous φ) (u : TimeField H T) :
    moment φ hφ u = ∫ r in 0..T, φ r • u r := by
  unfold moment
  rw [ContinuousLinearMap.lpPairing_eq_integral,intervalIntegral.integral_of_le hT,setIntegral_congr_set (μ:=volume) Ioc_ae_eq_Icc]
  apply integral_congr_ae; filter_upwards [(contLp (T:=T) hφ).coeFn_toLp] with r hr
  rw [hr]; rfl

abbrev Ambient (H : Type*) [NormedAddCommGroup H] (T : ℝ) := H × TimeField H T × TimeField H T

def testMoment {T : ℝ} (J : H →L[ℝ] H) (g : Test T) : Ambient H T →L[ℝ] H :=
  let q := ContinuousLinearMap.snd ℝ H (TimeField H T × TimeField H T)
  let u := (ContinuousLinearMap.fst ℝ (TimeField H T) (TimeField H T)).comp q
  let v := (ContinuousLinearMap.snd ℝ (TimeField H T) (TimeField H T)).comp q
  let a := ContinuousLinearMap.fst ℝ H (TimeField H T × TimeField H T)
  (J.comp J).comp ((moment (deriv g.φ) (g.smooth.continuous_deriv le_rfl)).comp u) +
    (moment g.φ g.smooth.continuous).comp v + (g.φ 0) • J.comp a

def trajectories (J : H →L[ℝ] H) (T : ℝ) : Submodule ℝ (Ambient H T) := ⨅ g : Test T, (testMoment J g).ker

theorem closed (J : H →L[ℝ] H) (T : ℝ) : IsClosed (trajectories J T : Set (Ambient H T)) := by
  change IsClosed (↑(⨅ g : Test T, (testMoment J g).ker) : Set (Ambient H T))
  rw [Submodule.coe_iInf]
  exact isClosed_iInter (fun g => (testMoment J g).isClosed_ker)

instance (J : H →L[ℝ] H) (T : ℝ) : CompleteSpace (trajectories J T) := (closed J T).completeSpace_coe

private theorem ibp {T : ℝ} (hT : 0 ≤ T) {z v : ℝ → H}
    (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (v r) r) (g : Test T) :
    (∫ r in 0..T, deriv g.φ r • z r) + (∫ r in 0..T, g.φ r • v r) + g.φ 0 • z 0 = 0 := by
  let w (r : ℝ) := g.φ r • z r
  have hw : AbsolutelyContinuousOnInterval w 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) g.smooth.contDiffOn.absolutelyContinuousOnInterval hz
  have h1 : IntervalIntegrable (fun r => deriv g.φ r • z r) volume 0 T :=
    ((g.smooth.continuous_deriv le_rfl).intervalIntegrable _ _).smul_continuousOn hz.continuousOn
  have h2 := hv.continuousOn_smul g.smooth.continuous.continuousOn
  rw [← intervalIntegral.integral_add h1 h2]
  have hw' : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt w (deriv g.φ r • z r + g.φ r • v r) r := by
    filter_upwards [hd] with r h hr
    exact ((g.smooth.differentiable (by simp) r).hasDerivAt.smul (h hr)).congr_deriv (add_comm _ _)
  rw [WeakTime.integral_of_ac hT hw (h1.add h2) hw']
  simp [w,g.terminal]

omit [NormedSpace ℝ H] [CompleteSpace H] in
private theorem int_mem {T : ℝ} (hT : 0 ≤ T) (f : TimeField H T) : IntervalIntegrable (fun r => f r) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((Lp.memLp f).integrable (by norm_num))

private theorem testMoment_eq {T : ℝ} (hT : 0 ≤ T) (J : H →L[ℝ] H) (g : Test T) (x : Ambient H T) :
    testMoment J g x = (∫ r in 0..T, deriv g.φ r • J (J (x.2.1 r))) +
      (∫ r in 0..T, g.φ r • x.2.2 r) + g.φ 0 • J x.1 := by
  change (J.comp J) (moment (deriv g.φ) (g.smooth.continuous_deriv le_rfl) x.2.1) + moment g.φ g.smooth.continuous x.2.2 + _ = _
  rw [moment_apply hT,moment_apply hT,
    ← ContinuousLinearMap.intervalIntegral_comp_comm ((J.comp J)) ((int_mem hT x.2.1).continuousOn_smul (g.smooth.continuous_deriv le_rfl).continuousOn)]
  simp

/-- The native distributional graph is exactly the prescribed Bochner primitive
with its initial trace. Equalities between time fields are modulo null sets. -/
theorem mem_iff_primitive {T : ℝ} (hT : 0 < T) (J : H →L[ℝ] H) (a : H) (u v : TimeField H T) :
    (a,u,v) ∈ trajectories J T ↔ (fun r => J (J (u r))) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => J a + ∫ r in 0..t, v r := by
  have hi := int_mem hT.le v
  let y (t : ℝ) := ∫ r in 0..t, v r
  have hy : AbsolutelyContinuousOnInterval y 0 T := StokesBand.ac_integral hi
  have dy : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (v r) r := by
    filter_upwards [hi.ae_hasDerivAt_integral] with r hr h
    exact hr ((uIcc_of_le hT.le).symm ▸ h) 0 left_mem_uIcc
  have IBP (c : H) (g : Test T) :
      (∫ r in 0..T, deriv g.φ r • (c+y r)) + (∫ r in 0..T, g.φ r • v r) + g.φ 0 • c = 0 := by
    have H := ibp hT.le ((contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add hy) hi
      (by filter_upwards [dy] with r hr h using (hr h).const_add c) g
    simpa [y] using H
  have sub {u₁ u₂ : ℝ → H} (he : u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂) (g : Test T) :
      (∫ r in 0..T, deriv g.φ r • u₁ r) = ∫ r in 0..T, deriv g.φ r • u₂ r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict he] with r h hr
    rw [h (Ioc_subset_Icc_self ((uIoc_of_le hT.le) ▸ hr))]
  simp only [trajectories,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
  constructor
  · intro hm
    have hh (g : Test T) := (testMoment_eq hT.le J g (a,u,v)).symm.trans (hm g)
    have hweak : WeakTime.WeakDerivativeOn T (fun r => J (J (u r))) (fun r => v r) := by
      intro φ hφ
      let g : Test T := ⟨φ,hφ.1.of_le (by simp),image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).2.false)⟩
      have zero : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).1.false)
      simpa [g,zero] using hh g
    have hU : IntervalIntegrable (fun r => J (J (u r))) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (((J.comp J).comp_memLp u).integrable (by norm_num))
    obtain ⟨c,_,he,_⟩ := WeakTime.primitive_rep hT hU hi hweak
    let g : Test T := ⟨fun r => 1-r/T,contDiff_const.sub (contDiff_id.div_const _),by simp [hT.ne']⟩
    have hg := hh g
    rw [sub he g] at hg
    have HC := IBP c g
    have h0 : g.φ 0 = 1 := by simp [g]
    rw [h0,one_smul] at hg HC
    have eq := add_left_cancel (hg.trans HC.symm)
    simpa only [eq] using he
  · intro h g
    rw [testMoment_eq hT.le,sub h g]; exact IBP (J a) g

/-- The actual Stokes coordinates of a distributional trajectory, including
the supplied trace and the signed unshifted forcing. -/
def coordinates {T : ℝ} (J D : H →L[ℝ] H) (ν : ℝ) :
    trajectories J T →L[ℝ] H × TimeField H T :=
  let q := ContinuousLinearMap.snd ℝ H (TimeField H T × TimeField H T)
  let u := (ContinuousLinearMap.fst ℝ (TimeField H T) (TimeField H T)).comp q
  let v := (ContinuousLinearMap.snd ℝ (TimeField H T) (TimeField H T)).comp q
  let a := ContinuousLinearMap.fst ℝ H (TimeField H T × TimeField H T)
  (a.prod (v + ν • (D.compLpL 2 (volume.restrict (Icc 0 T))).comp u)).comp (trajectories J T).subtypeL

theorem coordinates_apply {T : ℝ} (J D : H →L[ℝ] H) (ν : ℝ) (x : trajectories J T) :
    coordinates J D ν x = (x.1.1,x.1.2.2 + ν • D.compLp x.1.2.1) := rfl

theorem coordinates_force_ae {T : ℝ} (J D : H →L[ℝ] H) (ν : ℝ) (x : trajectories J T) :
    ∀ᵐ r ∂volume.restrict (Icc 0 T), (coordinates J D ν x).2 r = x.1.2.2 r + ν • D (x.1.2.1 r) := by
  rw [coordinates_apply]
  filter_upwards [Lp.coeFn_add x.1.2.2 (ν • D.compLp x.1.2.1),Lp.coeFn_smul ν (D.compLp x.1.2.1),
    D.coeFn_compLp x.1.2.1] with r ha hs hd
  rw [ha]; change _ + (ν • D.compLp x.1.2.1) r = _; rw [hs]; change _ + ν • (D.compLp x.1.2.1) r = _; rw [hd]


theorem weak_of_mem {T : ℝ} (hT : 0 ≤ T) (J : H →L[ℝ] H) (x : trajectories J T) :
    WeakTime.WeakDerivativeOn T (fun r => J (J (x.1.2.1 r))) (fun r => x.1.2.2 r) := by
  intro φ hφ
  let g : Test T := ⟨φ,hφ.1.of_le (by simp),image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).2.false)⟩
  have zero : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).1.false)
  have hh := x.2
  simp only [trajectories,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe] at hh
  have he : testMoment J g x.1 = 0 := hh g
  simpa [g,zero] using (testMoment_eq hT J g x.1).symm.trans he

#print axioms mem_iff_primitive

end
end AttackOnStokes.Bridges.StokesGraph
