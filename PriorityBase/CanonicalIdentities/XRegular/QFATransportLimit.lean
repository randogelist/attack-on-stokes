import XRegular.QFAWeakCrossTest
import XRegular.QFAMildResidual
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Continuity of finite-test transport work on the whole-space energy class. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon.QuasiFeffermanA QFA.Representation
open scoped ENNReal Interval Topology

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual weak velocity has a square-integrable H¹ graph in time and
bounded spatial L² norm. The graph stores its original weak gradient. -/
theorem weak_window_energy_classes {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {a : SpatialL2} {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν a u G) :
    let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
    MemLp u ∞ μ ∧ ∃ b : ℝ → PhysicalH1Sigma, MemLp b 2 μ ∧
      ∀ᵐ t ∂μ, (b t).val 0 = u t ∧ ∀ j : Fin 3, (b t).val j.succ = G t j := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have changeμ : (volume : Measure ℝ).restrict (Ioo 0 T) = μ := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hm := hu.velocity_aestronglyMeasurable T hT
  rw [changeμ] at hm
  have htime : ∀ᵐ t ∂μ, t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hb : MemLp u ∞ μ := memLp_top_of_bound hm ‖a‖ (htime.mono fun t ht =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu.velocity_energy_le_initial hν ht.1.le))
  refine ⟨hb,?_⟩
  let H := fun t => h1Pack (u t) (G t)
  have hH : MemLp H 2 μ := by
    apply memLp_piLp_iff.2
    intro i
    refine Fin.cases (hb.mono_exponent (by norm_num)) (fun j => ?_) i
    change MemLp (fun t => G t j) 2 μ
    simpa only [← changeμ] using hu.gradient_memLp T hT j
  have grad := hu.spatial_weak_gradient T hT
  rw [changeμ] at grad
  have hg : ∀ᵐ t ∂μ, H t ∈ physicalH1SigmaGraph := by
    filter_upwards [grad, htime] with t hd ht
    exact (physicalH1SigmaOfWeakGradient (u t) (G t) hd (hu.solenoidal t ht.1.le)).property
  let b := fun t => if h : H t ∈ physicalH1SigmaGraph then (⟨H t,h⟩ : PhysicalH1Sigma) else 0
  have eqn : (fun t => (b t).val) =ᵐ[μ] H := hg.mono fun t ht => by simp only [b,dif_pos ht]
  have hs : AEStronglyMeasurable b μ := Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    (hH.aestronglyMeasurable.congr eqn.symm)
  refine ⟨b,hH.mono hs (eqn.mono fun t ht => ?_),?_⟩
  · exact (congrArg norm ht).le
  · filter_upwards [eqn] with t ht
    exact ⟨congrArg (fun z : H1Ambient => z 0) ht, fun j => congrArg (fun z : H1Ambient => z j.succ) ht⟩

/-- For a fixed transporting energy-class velocity, convection against a
moving gradient and final velocity is continuous in the two Bochner norms.
The weak velocity is measured in L² of time with values in spatial L⁶. -/
theorem transport_work_tendsto {μ : Measure ℝ} (j : Fin 3)
    (b : Lp (Lp Space 6 volume) 2 μ)
    {D : ℕ → Lp (Lp Space 3 volume) 2 μ} {d : Lp (Lp Space 3 volume) 2 μ}
    {E : ℕ → Lp SpatialL2 ∞ μ} {e : Lp SpatialL2 ∞ μ}
    (hD : Tendsto D atTop (𝓝 d)) (hE : Tendsto E atTop (𝓝 e)) :
    Tendsto (fun n => ∫ s, inner ℝ (convectionCoordinate j (b s) (D n s)) (E n s) ∂μ)
      atTop (𝓝 (∫ s, inner ℝ (convectionCoordinate j (b s) (d s)) (e s) ∂μ)) := by
  let C := (convectionCoordinate j).holderL μ 2 2 1 b
  let P := (innerSL ℝ : SpatialL2 →L[ℝ] SpatialL2 →L[ℝ] ℝ).lpPairing μ 1 ∞
  have eqn (g : Lp (Lp Space 3 volume) 2 μ) (v : Lp SpatialL2 ∞ μ) :
      P (C g) v = ∫ s, inner ℝ (convectionCoordinate j (b s) (g s)) (v s) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(convectionCoordinate j).coeFn_holder (r := 1) b g] with s hs
    exact congrArg (fun y : SpatialL2 => inner ℝ y (v s)) hs
  simp_rw [← eqn]
  have hc : Continuous (fun z : Lp (Lp Space 3 volume) 2 μ × Lp SpatialL2 ∞ μ => P (C z.1) z.2) :=
    (P.continuous.comp (C.continuous.comp continuous_fst)).clm_apply continuous_snd
  change Tendsto ((fun z : Lp (Lp Space 3 volume) 2 μ × Lp SpatialL2 ∞ μ => P (C z.1) z.2) ∘ (fun n => (D n,E n))) atTop (𝓝 (P (C d) e))
  exact (hc.tendsto (d,e)).comp (hD.prodMk_nhds hE)

end AttackOnStokes.QFAEquivalence3
