import XRegular.QFAComparisonEdges
import XRegular.QFASpectralSmoothing
import QFASafeH1Restart.NonlinearRestart
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! C03: simultaneous uniform H¹ approximation and L²-time approximation
of the actual kinetic derivative. Use the already bounded native projected
heat lift and the existing finite-time test theorem. This is a proof
candidate, not a compiler receipt. The Steklov and polygonal routes remain
valid alternative paper constructions. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open LerayMultiplier
open scoped ENNReal Interval Topology FourierTransform

noncomputable section

def graphCoordinate (j : Fin 4) : PhysicalH1Sigma →L[ℝ] SpatialL2 :=
  (PiLp.proj 2 (fun _ : Fin 4 => SpatialL2) j).comp
    physicalH1SigmaGraph.toSubmodule.subtypeL

@[simp] theorem graphCoordinate_apply (j : Fin 4) (x : PhysicalH1Sigma) :
    graphCoordinate j x = x.val j := rfl

theorem graphCoordinate_contract (j : Fin 4) (x : PhysicalH1Sigma) :
    ‖graphCoordinate j x‖ ≤ ‖x‖ := PiLp.norm_apply_le x.val j

theorem state_continuousOn {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : ContinuousOn (state w) (Icc 0 w.duration) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun t : Icc (0 : ℝ) w.duration => restartWindowState w.path t.val)
  simp only [restartWindowState, dif_pos (Subtype.prop _)]
  exact w.path.val.1.continuous

theorem state_velocity_eq {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {t : ℝ} (ht : t ∈ Icc 0 w.duration) :
    vel w t = w.velocity t := by
  change (restartWindowState w.path t).val 0 =
    (w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val 0
  rw [restartWindowState, dif_pos ht, projIcc_of_mem _ ht]

theorem state_initial {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : state w 0 = d := by
  change restartWindowState w.path 0 = d
  rw [restartWindowState, dif_pos (show (0 : ℝ) ∈ Icc 0 w.duration
    from ⟨le_rfl,w.duration_pos.le⟩)]
  exact w.initial

/-- The actual L²-time derivative belongs to the range of Leray a.e.
Differentiate the equality of the clamped velocity and its projection;
do not assume that the derivative has an H¹ graph. -/
theorem mildRate_leray_fixed {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {q : ℝ → SpatialL2} (hq : MildRate w q) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 w.duration), realLeray (q t) = q t := by
  have fixed : (fun t => realLerayCLM (w.velocity t)) = w.velocity := by
    funext t
    change realLeray ((w.path.val.1 (projIcc 0 w.duration w.duration_pos.le t)).val 0) = _
    exact (LeraySolenoidal.realLeray_eq_self_iff_solenoidal _).mpr
      (physicalH1Sigma_solenoidal _)
  filter_upwards [hq.2.2] with t ht
  have h := realLerayCLM.hasFDerivAt.comp_hasDerivAt t ht.1
  rw [fixed] at h
  exact h.unique ht.1

def smoothTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem smoothTime_pos (n : ℕ) : 0 < smoothTime n := by unfold smoothTime; positivity

theorem smoothTime_zero : Tendsto smoothTime atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A fixed positive heat lag maps the entire kinetic carrier into the
physical graph; the Leray factor is already part of the native map. -/
def heatLift (n : ℕ) : SpatialL2 →L[ℝ] PhysicalH1Sigma :=
  projectedWholeSpaceHeatKernel (ν := 1) (by norm_num) (smoothTime n)

def heatGraph (n : ℕ) : PhysicalH1Sigma →L[ℝ] PhysicalH1Sigma :=
  (heatLift n).comp (graphCoordinate 0)

def heatRead (n : ℕ) : SpatialL2 →L[ℝ] SpatialL2 :=
  (graphCoordinate 0).comp (heatLift n)

theorem heatRead_eq (n : ℕ) (u : SpatialL2) :
    heatRead n u = realWholeSpaceHeat (ν := 1) (by norm_num) (smoothTime_pos n).le
      (realLeray u) :=
  projectedWholeSpaceHeatKernel_velocity (by norm_num) (smoothTime_pos n) u

theorem heatGraph_eq (n : ℕ) (x : PhysicalH1Sigma) :
    heatGraph n x = wholeSpaceHeatH1Sigma (ν := 1) (by norm_num) (smoothTime_pos n).le x := by
  apply physicalH1Sigma_velocity_injective
  change heatRead n (x.val 0) = realWholeSpaceHeat (ν := 1) (by norm_num)
    (smoothTime_pos n).le (x.val 0)
  rw [heatRead_eq, (LeraySolenoidal.realLeray_eq_self_iff_solenoidal _).mpr
    (physicalH1Sigma_solenoidal x)]

theorem heatGraph_contract (n : ℕ) (x : PhysicalH1Sigma) :
    ‖heatGraph n x‖ ≤ ‖x‖ := by
  rw [heatGraph_eq]
  exact norm_wholeSpaceHeatH1Sigma_le _ _ _

theorem heatGraph_strong (x : PhysicalH1Sigma) :
    Tendsto (fun n => heatGraph n x) atTop (𝓝 x) := by
  have h := ((continuous_wholeSpaceHeatH1Sigma (ν := 1) (by norm_num) x).tendsto 0).comp
    smoothTime_zero
  have lim : Tendsto (fun n => wholeSpaceHeatH1Sigma (ν := 1) (by norm_num)
      (le_max_right (smoothTime n) 0) x) atTop (𝓝 x) := by
    simpa only [Function.comp_def,max_self,wholeSpaceHeatH1Sigma_zero] using h
  apply lim.congr
  intro n
  rw [heatGraph_eq]
  simp only [max_eq_left (smoothTime_pos n).le]

theorem heatRead_contract (n : ℕ) (x : SpatialL2) :
    ‖heatRead n x‖ ≤ ‖x‖ := by
  rw [heatRead_eq]
  exact (norm_realWholeSpaceHeat_le _ _ _).trans (norm_realLeray_le x)

theorem heatRead_strong (x : SpatialL2) (hx : realLeray x = x) :
    Tendsto (fun n => heatRead n x) atTop (𝓝 x) := by
  let T := Lp.fourierTransformₗᵢ Space ComplexVector
  have hc : Continuous (fun t : ℝ =>
      realWholeSpaceHeat (ν := 1) (by norm_num) (le_max_right t 0) x) :=
    RealFourier.realPartL2CLM.continuous.comp (T.symm.continuous.comp
      (continuous_wholeSpaceHeatFourier (ν := 1) (by norm_num) (𝓕 (complexifyL2 x))))
  have h := (hc.tendsto 0).comp smoothTime_zero
  have lim : Tendsto (fun n => realWholeSpaceHeat (ν := 1) (by norm_num)
      (le_max_right (smoothTime n) 0) x) atTop (𝓝 x) := by
    simpa only [Function.comp_def,max_self,realWholeSpaceHeat_zero] using h
  apply lim.congr
  intro n
  rw [heatRead_eq,hx]
  simp only [max_eq_left (smoothTime_pos n).le]

/-- Uniform strong convergence of contractions on the compact image of
a continuous H¹ path. Same finite-net argument as SpectralSmoothing. -/
theorem heatGraph_uniform {T : ℝ} {V : ℝ → PhysicalH1Sigma}
    (hV : ContinuousOn V (Icc 0 T)) :
    TendstoUniformlyOn (fun n t => heatGraph n (V t)) V atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨S,hS,hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc.image_of_continuousOn hV).totallyBounded (ε/3) (by positivity)
  have uniform : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, dist (heatGraph n x) x < ε / 3 :=
    hS.eventually_all.mpr (fun x _ => Metric.tendsto_nhds.mp
      (heatGraph_strong x) (ε/3) (by positivity))
  filter_upwards [uniform] with n hn
  intro t ht
  obtain ⟨x,hx,htx⟩ := mem_iUnion₂.mp (hcov ⟨t,ht,rfl⟩)
  have he : dist (V t) x < ε / 3 := htx
  have hc : dist (heatGraph n x) (heatGraph n (V t)) ≤ dist x (V t) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact heatGraph_contract _ _
  have tr := (dist_triangle (V t) x (heatGraph n (V t))).trans
    (add_le_add (le_refl _) (dist_triangle x (heatGraph n x) (heatGraph n (V t))))
  rw [dist_comm x (heatGraph n x)] at tr
  rw [dist_comm x (V t)] at hc
  linarith only [tr,hc,he,hn x hx]

/-- Dominated convergence for the projected heat smoothing of a kinetic
rate that is fixed by Leray almost everywhere. -/
theorem heatRead_tendsto_L2 {μ : Measure ℝ} {q : ℝ → SpatialL2}
    (hq : MemLp q 2 μ) (fixed : ∀ᵐ t ∂μ, realLeray (q t) = q t) :
    Tendsto (fun n => eLpNorm (fun t => heatRead n (q t) - q t) 2 μ) atTop (𝓝 0) := by
  let e (n : ℕ) (t : ℝ) := heatRead n (q t) - q t
  have he n : MemLp (e n) 2 μ := ((heatRead n).comp_memLp' hq).sub hq
  have hb (n : ℕ) (t : ℝ) : ‖e n t‖^2 ≤ 4 * ‖q t‖^2 := by
    have h := (norm_sub_le (heatRead n (q t)) (q t)).trans
      (add_le_add (heatRead_contract n (q t)) (le_refl ‖q t‖))
    calc
      _ ≤ (‖q t‖ + ‖q t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ = _ := by ring
  have lim : ∀ᵐ t ∂μ, Tendsto (fun n => ‖e n t‖^2) atTop (𝓝 0) := by
    filter_upwards [fixed] with t ht
    simpa [e] using (((heatRead_strong (q t) ht).sub_const (q t)).norm.pow 2)
  have hi := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => ‖e n t‖^2) (f := fun _ => 0) (fun t => 4 * ‖q t‖^2)
    (fun n => (he n).1.norm.pow 2) ((hq.integrable_norm_pow (p := 2) (by decide)).const_mul 4)
    (fun n => Eventually.of_forall fun t => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb n t) lim
  simp only [integral_zero] at hi
  have root := ENNReal.tendsto_ofReal (Real.continuous_sqrt.continuousAt.tendsto.comp hi)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at root
  apply root.congr
  intro n
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (he n)]
  norm_num [Function.comp_def,Real.sqrt_eq_rpow,one_div,e]

/-- At each heat scale, take the existing graph-valued finite-time test
approximation, using a graph-valued primitive of the lifted kinetic rate. -/
theorem finite_tests_at_heatScale (g : TestGraphCalibration) (density : C01 g)
    {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {q : ℝ → SpatialL2} (hq : MildRate w q)
    (n : ℕ) :
    ∃ (m : ℕ) (f : Fin m → SpatialMomentumTest) (η : Fin m → ℝ → ℝ),
      (∀ i, AbsolutelyContinuousOnInterval (η i) 0 w.duration) ∧
      (∀ t ∈ Icc 0 w.duration,
        ‖(∑ i, η i t • g.graph (f i)) - heatGraph n (state w t)‖ < smoothTime n) ∧
      eLpNorm (fun t => (∑ i, deriv (η i) t • (f i).toSpatialL2) -
        heatRead n (q t)) 2 (volume.restrict (Ioc 0 w.duration)) <
        ENNReal.ofReal (smoothTime n) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 w.duration)
  have hmem : MemLp (fun t => heatLift n (q t)) 2 μ :=
    (heatLift n).comp_memLp' hq.1
  let Q : Lp PhysicalH1Sigma 2 μ := hmem.toLp _
  have hQ : (⇑Q) =ᵐ[μ] fun t => heatLift n (q t) := hmem.coeFn_toLp
  have prim (t : ℝ) (ht : t ∈ Icc 0 w.duration) :
      heatGraph n (state w t) =
        heatLift n (d.val 0) + ∫ s in (0 : ℝ)..t, Q s := by
    have sub : Ioc (0 : ℝ) t ⊆ Ioc 0 w.duration := Ioc_subset_Ioc le_rfl ht.2
    have intg : IntervalIntegrable q volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        ((hq.1.integrable (by norm_num)).mono_set sub)
    have integralEq : (∫ s in (0 : ℝ)..t, Q s) =
        ∫ s in (0 : ℝ)..t, heatLift n (q s) := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset sub hQ
    change heatLift n (vel w t) = _
    rw [state_velocity_eq w ht,hq.2.1 t ht,map_add,integralEq,
      (heatLift n).intervalIntegral_comp_comm intg]
  obtain ⟨m,f,η,ac,unif,der⟩ := exists_finite_time_tests w.duration_pos.le
    g.graph density.2 (density.1 (heatLift n (d.val 0))) Q
    (.of_forall fun t => density.1 (Q t)) (smoothTime_pos n)
  refine ⟨m,f,η,ac,fun t ht => ?_,?_⟩
  · rw [prim t ht]
    exact unif t ht
  · apply lt_of_le_of_lt ?_ der
    apply eLpNorm_mono_ae
    filter_upwards [hQ] with t ht
    let x := ∑ i, deriv (η i) t • g.graph (f i)
    have hx : graphCoordinate 0 x = ∑ i, deriv (η i) t • (f i).toSpatialL2 := by
      simp only [x,map_sum,map_smul,graphCoordinate_apply,g.velocity]
    have hread : graphCoordinate 0 (Q t) = heatRead n (q t) := by
      rw [ht]
      rfl
    have hc := graphCoordinate_contract 0 (x - Q t)
    rw [map_sub,hx,hread] at hc
    exact hc

/-- C03. One diagonal sequence works in both norms, with the original
compact tests and every prefix AC coefficient retained. -/
theorem edge_C03 (g : TestGraphCalibration) : C01 g → C03 g := by
  intro density ν hν d w q hq
  classical
  choose count f η ac unif der using fun n =>
    finite_tests_at_heatScale g density w hq n
  let V := state w
  let μ : Measure ℝ := volume.restrict (Ioc 0 w.duration)
  let A (n : ℕ) (t : ℝ) := ∑ i, η n i t • g.graph (f n i)
  let B (n : ℕ) (t : ℝ) := ∑ i, deriv (η n i) t • (f n i).toSpatialL2
  have hA : TendstoUniformlyOn A V atTop (Icc 0 w.duration) := by
    have hU := heatGraph_uniform (state_continuousOn w)
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    intro ε hε
    filter_upwards [hU (ε/2) (half_pos hε),
      smoothTime_zero.eventually_lt_const (half_pos hε)] with n hn hs
    intro t ht
    have he : dist (heatGraph n (V t)) (A n t) < smoothTime n := by
      simpa only [dist_eq_norm,norm_sub_rev,A,V] using unif n t ht
    exact (dist_triangle (V t) (heatGraph n (V t)) (A n t)).trans_lt
      (by linarith only [hn t ht,he,hs])
  have endpoint (t : ℝ) (ht : t ∈ Icc 0 w.duration) :
      Tendsto (fun n => finiteTestVelocity (f n) (η n) t) atTop (𝓝 ((V t).val 0)) := by
    have h : Tendsto (fun n => A n t) atTop (𝓝 (V t)) := hA.tendsto_at ht
    have eq (n : ℕ) : graphCoordinate 0 (A n t) = finiteTestVelocity (f n) (η n) t := by
      simp only [A,finiteTestVelocity,map_sum,map_smul,graphCoordinate_apply,g.velocity]
    simpa only [Function.comp_def,eq,graphCoordinate_apply] using
      ((graphCoordinate 0).continuous.tendsto (V t)).comp h
  have hB (n : ℕ) : AEStronglyMeasurable (B n) μ := by
    have sum (S : Finset (Fin (count n))) :
        AEStronglyMeasurable
          (fun t => ∑ i ∈ S, deriv (η n i) t • (f n i).toSpatialL2) μ := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
      | insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((aestronglyMeasurable_deriv (η n i) μ).smul
          aestronglyMeasurable_const).add ih
    exact sum Finset.univ
  have he (n : ℕ) : AEStronglyMeasurable (fun t => B n t - heatRead n (q t)) μ :=
    (hB n).sub ((heatRead n).continuous.comp_aestronglyMeasurable hq.1.1)
  have hf (n : ℕ) : AEStronglyMeasurable (fun t => heatRead n (q t) - q t) μ :=
    ((heatRead n).continuous.comp_aestronglyMeasurable hq.1.1).sub hq.1.1
  have hlim := heatRead_tendsto_L2 hq.1 (mildRate_leray_fixed w hq)
  have hz : Tendsto (fun n => ENNReal.ofReal (smoothTime n) +
      eLpNorm (fun t => heatRead n (q t) - q t) 2 μ) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,zero_add] using
      (ENNReal.tendsto_ofReal smoothTime_zero).add hlim
  have hd : Tendsto (fun n => eLpNorm (fun t => B n t - q t) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le _) (fun n => ?_)
    have bound := eLpNorm_add_le (he n) (hf n) (p := 2) (by norm_num)
    have eq : ((fun t => B n t - heatRead n (q t)) +
        (fun t => heatRead n (q t) - q t)) = fun t => B n t - q t := by
      funext t
      simp only [Pi.add_apply]
      abel
    rw [eq] at bound
    exact bound.trans (add_le_add_right (der n).le _)
  refine ⟨⟨count,f,η,?_,hA,endpoint,hd⟩⟩
  intro r hr n i
  apply (ac n i).mono
  rw [uIcc_of_le hr.1.le,uIcc_of_le w.duration_pos.le]
  exact Icc_subset_Icc le_rfl hr.2

end
end AttackOnStokes.QFAEquivalence3.BottomUp
