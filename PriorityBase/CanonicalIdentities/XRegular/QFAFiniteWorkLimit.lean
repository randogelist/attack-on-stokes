import XRegular.QFAStressWorkEdges
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! C04: calibration and limit of the actual finite-test work. The
convection and viscosity are combined into fixed stress columns. No
space-L³ convergence of moving gradients is needed. All limits are on
every prefix of the same original physical mild/weak pair. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Representation
open scoped ENNReal Interval Topology

noncomputable section

/-- Kinetic L² pairing convergence. The approximants need only be
measurable and eventually have finite L² error. -/
theorem l2_pairing_tendsto {μ : Measure ℝ} {U q : ℝ → SpatialL2}
    {B : ℕ → ℝ → SpatialL2} (hU : MemLp U 2 μ) (hq : MemLp q 2 μ)
    (hB : ∀ n, AEStronglyMeasurable (B n) μ)
    (lim : Tendsto (fun n => eLpNorm (fun t => B n t-q t) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, inner ℝ (U t) (B n t) ∂μ) atTop
      (𝓝 (∫ t, inner ℝ (U t) (q t) ∂μ)) := by
  let V := hU.toLp U
  have hnorm : Tendsto (fun n => ‖V‖ *
      (eLpNorm (fun t => B n t-q t) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,mul_zero] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_mul ‖V‖
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lim.eventually_lt_const ENNReal.zero_lt_top,
    hnorm.eventually_lt_const hε] with n hn hs
  let e := fun t => B n t-q t
  have he : MemLp e 2 μ := ⟨(hB n).sub hq.1,hn⟩
  have hbn : MemLp (B n) 2 μ := by
    have H := he.add hq
    have eq : e + q = B n := by funext t; simp [e]
    rwa [eq] at H
  have intPair {z : ℝ → SpatialL2} (hz : MemLp z 2 μ) :
      Integrable (fun t => inner ℝ (U t) (z t)) μ := by
    apply (hU.norm.integrable_mul hz.norm).mono' (hU.1.inner hz.1)
    exact .of_forall fun t => norm_inner_le_norm (U t) (z t)
  let E := he.toLp e
  have eq : (∫ t, inner ℝ (U t) (e t) ∂μ) = inner ℝ V E := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp,he.coeFn_toLp] with t ht he'
    exact congrArg₂ (inner ℝ) ht.symm he'.symm
  have hnE : ‖E‖ = (eLpNorm e 2 μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae he.coeFn_toLp]
  rw [dist_eq_norm,← integral_sub (intPair hbn) (intPair hq)]
  have integrand : (fun t => inner ℝ (U t) (B n t) - inner ℝ (U t) (q t)) =
      fun t => inner ℝ (U t) (e t) := by
    funext t
    rw [← inner_sub_right]
  rw [integrand,eq]
  exact (norm_inner_le_norm V E).trans_lt (by rw [hnE]; exact hs)

/-- All compact test derivatives have the actual graph gradient, not
an unrelated choice of a dissipation witness. -/
theorem compact_dissipation_graph (g : TestGraphCalibration)
    (f : SpatialMomentumTest) (G : WeakGradient) (t : ℝ) :
    f.dissipation G t = ∑ j : Fin 3, inner ℝ (G t j) ((g.graph f).val j.succ) := by
  let D (j : Fin 3) := (g.graph f).val j.succ
  have hi (j : Fin 3) : Integrable (fun x : Space => inner ℝ (G t j x) (D j x)) volume := by
    apply ((Lp.memLp (G t j)).norm.integrable_mul (Lp.memLp (D j)).norm).mono'
      ((Lp.aestronglyMeasurable (G t j)).inner (Lp.aestronglyMeasurable (D j)))
    exact .of_forall fun x => norm_inner_le_norm (G t j x) (D j x)
  change f.dissipation G t = ∑ j, inner ℝ (G t j) (D j)
  simp_rw [MeasureTheory.L2.inner_def]
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  unfold SpatialMomentumTest.dissipation
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (g.gradient f)] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg (inner ℝ (G t j x)) (hx j).symm

theorem compact_convection_graph (g : TestGraphCalibration)
    (f : SpatialMomentumTest) (u : Velocity) (t : ℝ) :
    f.convection u t =
      transport (u t) (fun j => (g.graph f).val j.succ) (u t) := by
  unfold SpatialMomentumTest.convection transport
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (g.gradient f)] with x hx
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  have coord : inner ℝ (u t x) (coordinateVector j) = (u t x) j := by
    simpa only [coordinateVector,EuclideanSpace.basisFun_apply] using
      EuclideanSpace.inner_basisFun_real (Fin 3) (u t x) j
  rw [real_inner_smul_left,coord,hx j,real_inner_comm
    (fderiv ℝ f.value x (coordinateVector j)) (u t x)]

def movingGraph {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (n : ℕ) (t : ℝ) : PhysicalH1Sigma :=
  ∑ i, m.coeff n i t • g.graph (m.tests n i)

def movingRate {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (n : ℕ) (t : ℝ) : SpatialL2 :=
  ∑ i, deriv (m.coeff n i) t • (m.tests n i).toSpatialL2

theorem movingGraph_coord {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (n : ℕ) (t : ℝ) (j : Fin 4) :
    (movingGraph m n t).val j = ∑ i, m.coeff n i t • (g.graph (m.tests n i)).val j := by
  change graphCoordinate j (movingGraph m n t) = _
  simp only [movingGraph,map_sum,map_smul,graphCoordinate_apply]

theorem movingGraph_velocity {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (n : ℕ) (t : ℝ) :
    (movingGraph m n t).val 0 = finiteTestVelocity (m.tests n) (m.coeff n) t := by
  rw [movingGraph_coord]
  simp only [finiteTestVelocity,g.velocity]

theorem movingRate_measurable {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (n : ℕ) (μ : Measure ℝ) :
    AEStronglyMeasurable (movingRate m n) μ := by
  have sum (S : Finset (Fin (m.count n))) :
      AEStronglyMeasurable
        (fun t => ∑ i ∈ S, deriv (m.coeff n i) t • (m.tests n i).toSpatialL2) μ := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((aestronglyMeasurable_deriv (m.coeff n i) μ).smul
        aestronglyMeasurable_const).add ih
  exact sum Finset.univ

theorem movingGraph_continuousOn {g : TestGraphCalibration} {T : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (hT : 0 < T) (n : ℕ) :
    ContinuousOn (movingGraph m n) (Icc 0 T) := by
  have sum (S : Finset (Fin (m.count n))) :
      ContinuousOn (fun t => ∑ i ∈ S, m.coeff n i t • g.graph (m.tests n i))
        (Icc 0 T) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      have h := (m.ac_prefix T ⟨hT,le_rfl⟩ n i).continuousOn
      rw [uIcc_of_le hT.le] at h
      exact (h.smul continuousOn_const).add ih
  exact sum Finset.univ

/-- The uniform graph limit is sufficient for every fixed L¹ column.
This is applied to both the stress and the original viscous gradient. -/
theorem moving_column_tendsto {g : TestGraphCalibration} {T r : ℝ}
    {V : ℝ → PhysicalH1Sigma} {q : ℝ → SpatialL2}
    (m : MovingTests g T V q) (hT : 0 < T) (hr : r ∈ Ioc 0 T)
    (hV : ContinuousOn V (Icc 0 T)) (F : ℝ → SpatialL2)
    (hF : Integrable F (volume.restrict (Ioc 0 r))) (j : Fin 4) :
    Tendsto (fun n => ∫ t, inner ℝ (F t) ((movingGraph m n t).val j)
      ∂volume.restrict (Ioc 0 r)) atTop
      (𝓝 (∫ t, inner ℝ (F t) ((V t).val j) ∂volume.restrict (Ioc 0 r))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  have sub : Ioc (0 : ℝ) r ⊆ Icc 0 T := fun t ht => ⟨ht.1.le,ht.2.trans hr.2⟩
  have mem : ∀ᵐ t ∂μ, t ∈ Ioc 0 r := ae_restrict_mem measurableSet_Ioc
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hA := m.uniform_graph
  change TendstoUniformlyOn (movingGraph m) V atTop (Icc 0 T) at hA
  have close := Metric.tendstoUniformlyOn_iff.mp hA 1 zero_lt_one
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖F t‖ * (1+max 0 K))
  · exact .of_forall fun n => hF.1.inner
      (((graphCoordinate j).continuous.comp_continuousOn
        (movingGraph_continuousOn m hT n)).mono sub |>.aestronglyMeasurable_of_isSeparable
          measurableSet_Ioc (.of_separableSpace _))
  · filter_upwards [close] with n hn
    filter_upwards [mem] with t ht
    have ht' := sub ht
    have he : ‖movingGraph m n t - V t‖ < 1 := by
      simpa only [dist_eq_norm,norm_sub_rev] using hn t ht'
    have hb : ‖movingGraph m n t‖ ≤ 1+max 0 K := by
      calc
        ‖movingGraph m n t‖ = ‖(movingGraph m n t-V t)+V t‖ := by rw [sub_add_cancel]
        _ ≤ ‖movingGraph m n t-V t‖+‖V t‖ := norm_add_le _ _
        _ ≤ 1+max 0 K := add_le_add he.le ((hK t ht').trans (le_max_right _ _))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((graphCoordinate_contract j (movingGraph m n t)).trans hb) (norm_nonneg _))
  · exact hF.norm.mul_const _
  · filter_upwards [mem] with t ht
    have hh := ((graphCoordinate j).continuous.tendsto (V t)).comp (hA.tendsto_at (sub ht))
    exact tendsto_const_nhds.inner hh

/-- C04, full finite-work convergence on the exact native window.
C03 supplies the moving-test family; this theorem does not assume any
weak-strong uniqueness or kinetic equality. -/
theorem edge_C04WorkLimit (g : TestGraphCalibration) : C04WorkLimit g := by
  intro ν hν d w q hq u G hu m r hr
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  let μT : Measure ℝ := volume.restrict (Ioc 0 w.duration)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have sub : μ ≤ μT := Measure.restrict_mono (Ioc_subset_Ioc le_rfl hr.2) le_rfl
  have hU : MemLp u 2 μ := (((weak_window_energy_classes hν.le hr.1 hu).1).mono_exponent
    (by norm_num))
  have hQ : MemLp q 2 μ := hq.1.mono_measure sub
  have hB := fun n => movingRate_measurable m n μ
  have hd : Tendsto (fun n => eLpNorm (fun t => movingRate m n t-q t) 2 μ)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m.derivative
      (fun _ => zero_le _) (fun n => ?_)
    exact eLpNorm_mono_measure _ sub
  have temporal := l2_pairing_tendsto hU hQ hB hd
  obtain ⟨F,hF,hrep⟩ := weak_stress_family hν.le hr.1 hu
  have hG (j : Fin 3) : MemLp (fun t => G t j) 2 μ := by
    have h := hu.gradient_memLp r hr.1 j
    rw [restrict_Ioo_eq_restrict_Ioc] at h
    exact h
  let P (j : Fin 3) (t : ℝ) := F j t - ν • G t j
  have hP (j : Fin 3) : Integrable (P j) μ :=
    (hF j).sub (((hG j).integrable (by norm_num)).const_smul ν)
  have col (j : Fin 3) := moving_column_tendsto m w.duration_pos hr
    (state_continuousOn w) (P j) (hP j) j.succ
  have limit := temporal.add (((col 0).add (col 1)).add (col 2))
  have mem : ∀ᵐ t ∂μ, t ∈ Ioc 0 r := ae_restrict_mem measurableSet_Ioc
  have intColumn (X : ℝ → PhysicalH1Sigma)
      (hx : ContinuousOn X (Icc 0 w.duration)) (j : Fin 3) :
      Integrable (fun t => inner ℝ (P j t) ((X t).val j.succ)) μ := by
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
    have hsub : Ioc (0 : ℝ) r ⊆ Icc 0 w.duration :=
      fun t ht => ⟨ht.1.le,ht.2.trans hr.2⟩
    have hm := (((graphCoordinate j.succ).continuous.comp_continuousOn hx).mono hsub
      |>.aestronglyMeasurable_of_isSeparable measurableSet_Ioc (.of_separableSpace _))
    apply ((hP j).norm.mul_const (max 0 K)).mono' ((hP j).1.inner hm)
    filter_upwards [mem] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((graphCoordinate_contract j.succ (X t)).trans
        ((hK t (hsub ht)).trans (le_max_right _ _))) (norm_nonneg _))
  have workPoint (n : ℕ) : ∀ᵐ t ∂μ,
      (∑ i, (deriv (m.coeff n i) t * (m.tests n i).pairing u t +
        m.coeff n i t * ((m.tests n i).convection u t -
          ν * (m.tests n i).dissipation G t))) =
      inner ℝ (u t) (movingRate m n t) +
        ∑ j : Fin 3, inner ℝ (P j t) ((movingGraph m n t).val j.succ) := by
    filter_upwards [hrep] with t ht
    have conv (i : Fin (m.count n)) :
        (m.tests n i).convection u t =
          ∑ j, inner ℝ (F j t) ((g.graph (m.tests n i)).val j.succ) :=
      (compact_convection_graph g _ u t).trans (ht _)
    simp only [SpatialMomentumTest.pairing_eq_inner,conv,
      compact_dissipation_graph g,movingRate,movingGraph_coord,
      P,inner_sub_left,real_inner_smul_left,inner_sum,real_inner_smul_right,
      real_inner_comm (G t _),Finset.mul_sum,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have actualPoint : ∀ᵐ t ∂μ,
      inner ℝ (u t) (q t) + transport (u t) (grad w t) (u t) -
        ν * mixedGradient w G t =
      inner ℝ (u t) (q t) + ∑ j : Fin 3, inner ℝ (P j t) (grad w t j) := by
    filter_upwards [hrep] with t ht
    rw [ht]
    simp only [mixedGradient,P,inner_sub_left,real_inner_smul_left,
      real_inner_comm (G t _),Finset.sum_sub_distrib,Finset.mul_sum]
    ring
  have split {X : ℝ → PhysicalH1Sigma} {z : ℝ → SpatialL2}
      (hx : ContinuousOn X (Icc 0 w.duration)) (hz : MemLp z 2 μ) :
      (∫ t, inner ℝ (u t) (z t) + ∑ j : Fin 3, inner ℝ (P j t) ((X t).val j.succ) ∂μ) =
      (∫ t, inner ℝ (u t) (z t) ∂μ) +
        (((∫ t, inner ℝ (P 0 t) ((X t).val (Fin.succ 0)) ∂μ) +
          (∫ t, inner ℝ (P 1 t) ((X t).val (Fin.succ 1)) ∂μ)) +
          (∫ t, inner ℝ (P 2 t) ((X t).val (Fin.succ 2)) ∂μ)) := by
    have it : Integrable (fun t => inner ℝ (u t) (z t)) μ := by
      apply (hU.norm.integrable_mul hz.norm).mono' (hU.1.inner hz.1)
      exact .of_forall fun t => norm_inner_le_norm (u t) (z t)
    have i := intColumn X hx
    simp only [Fin.sum_univ_three]
    rw [integral_add it ((i 0).add ((i 1).add (i 2))),
      integral_add (i 0) ((i 1).add (i 2)),integral_add (i 1) (i 2)]
    ring
  have targetEq : actualWork w q u G r =
      (∫ t, inner ℝ (u t) (q t) ∂μ) +
        (((∫ t, inner ℝ (P 0 t) (grad w t 0) ∂μ) +
          (∫ t, inner ℝ (P 1 t) (grad w t 1) ∂μ)) +
          (∫ t, inner ℝ (P 2 t) (grad w t 2) ∂μ)) := by
    unfold actualWork
    rw [intervalIntegral.integral_of_le hr.1.le]
    exact (integral_congr_ae actualPoint).trans (split (state_continuousOn w) hQ)
  rw [targetEq]
  apply limit.congr'
  filter_upwards [hd.eventually_lt_const ENNReal.zero_lt_top] with n hn
  have hBn : MemLp (movingRate m n) 2 μ := by
    have he : MemLp (fun t => movingRate m n t-q t) 2 μ := ⟨(hB n).sub hQ.1,hn⟩
    have h := he.add hQ
    have eq : (fun t => movingRate m n t-q t) + q = movingRate m n := by
      funext t; simp
    rwa [eq] at h
  unfold finiteTestWork
  rw [intervalIntegral.integral_of_le hr.1.le]
  exact ((integral_congr_ae (workPoint n)).trans
    (split (movingGraph_continuousOn m w.duration_pos n) hBn)).symm

/-- The entire C04 receiving proposition, not just integrability. -/
theorem edge_C04 (g : TestGraphCalibration) : C04 g :=
  edge_C04_of_work_limit g (edge_C04WorkLimit g)

end
end AttackOnStokes.QFAEquivalence3.BottomUp
