import WeakMomentum
import PlanarLocalCompactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace D1Transfer.TimeLimit
open ModifiedNSE WeakMomentum MeasureTheory Filter Set Metric
open scoped Topology Interval ContDiff

/-- Joint convergence as the index tends along a filter and time approaches a point
gives uniform convergence on compact time sets, even for an ultrafilter. -/
theorem uniform_of_joint {ι T E : Type*} [TopologicalSpace T] [PseudoMetricSpace E]
    {l : Filter ι} [l.NeBot] {K : Set T} (hK : IsCompact K) {V : ι → T → E} {U : T → E}
    (joint : ∀ t ∈ K, Tendsto (fun p : ι × T => V p.1 p.2) (l ×ˢ 𝓝[K] t) (𝓝 (U t))) :
    ContinuousOn U K ∧ TendstoUniformlyOn V U l K := by
  have slice (t : T) (ht : t ∈ K) : Tendsto (fun i => V i t) l (𝓝 (U t)) :=
    (joint t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
  have cont : ContinuousOn U K := by
    intro t ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have H := Metric.tendsto_nhds.mp (joint t ht) (ε/2) (half_pos hε)
    obtain ⟨A,hA,B,hB,sub⟩ := mem_prod_iff.mp H
    filter_upwards [hB,self_mem_nhdsWithin] with s hs hsK
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_of_tendsto ((slice s hsK).dist (tendsto_const_nhds (x := U t)))
    filter_upwards [hA] with i hi
    exact (show dist (V i s) (U t) < ε/2 from sub (show (i,s) ∈ A ×ˢ B from ⟨hi,hs⟩)).le
  refine ⟨cont,(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_⟩
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  exact (((cont t ht).tendsto.comp tendsto_snd).prodMk_nhds (joint t ht)).mono_right (nhds_le_uniformity _)

/-- Pass a finite time integral along any nontrivial filter using uniform control
on the entire interval. -/
theorem interval_integral_of_joint {ι : Type*} {l : Filter ι} [l.NeBot] {V : ι → ℝ → ℝ} {U : ℝ → ℝ}
    {a b : ℝ} (cont : ∀ᶠ i in l, IntervalIntegrable (V i) volume a b)
    (joint : ∀ t ∈ uIcc a b, Tendsto (fun p : ι × ℝ => V p.1 p.2) (l ×ˢ 𝓝[uIcc a b] t) (𝓝 (U t))) :
    Tendsto (fun i => ∫ s in a..b, V i s) l (𝓝 (∫ s in a..b, U s)) := by
  obtain ⟨hc,unif⟩ := uniform_of_joint isCompact_uIcc joint
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (|b-a|+1)
  have den : 0 < |b-a|+1 := by positivity
  have hδ : 0 < δ := div_pos hε den
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif δ hδ,cont] with i hi ci
  rw [Real.dist_eq,← intervalIntegral.integral_sub ci hc.intervalIntegrable]
  have bd : ‖∫ s in a..b, V i s - U s‖ ≤ δ*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    simpa [Real.norm_eq_abs, Real.dist_eq,abs_sub_comm] using (hi s (uIoc_subset_uIcc hs)).le
  apply bd.trans_lt
  have h := (div_mul_cancel₀ ε den.ne')
  dsimp [δ] at *
  nlinarith

private abbrev X := Euclidean.Space 2
private abbrev Field := Euclidean.Field 2
private noncomputable abbrev H := Lp X 2 (volume : Measure X)
private noncomputable abbrev mult : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
private abbrev pr (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private noncomputable def kernel (φ : Field) (i j : Fin 2) (x : X) := fderiv ℝ (fun y => φ y i) x (Euclidean.basis j)
private theorem weights {φ : Field} (h : ContDiff ℝ ∞ φ) :
    (ContDiff ℝ ∞ (Euclidean.laplacian φ) ∧ tsupport (Euclidean.laplacian φ) ⊆ tsupport φ) ∧
    ∀ i j, Continuous (kernel φ i j) ∧ tsupport (kernel φ i j) ⊆ tsupport φ := by
  have sm (v : Field) (hv : ContDiff ℝ ∞ v) (j : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ v x (Euclidean.basis j)) :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨⟨ContDiff.sum (fun j _ => sm _ (sm _ h j) j),?_⟩,?_⟩
  · apply (isClosed_tsupport _).closure_subset_iff.mpr
    intro x hx
    by_contra hn
    apply hx
    exact Finset.sum_eq_zero fun j _ => by
      have off : x ∉ tsupport (Euclidean.spatialDerivative φ j) :=
        fun hx => hn ((tsupport_fderiv_apply_subset ℝ _).trans Subset.rfl hx)
      simp [fderiv_of_notMem_tsupport ℝ off]
  intro i j
  have c := (pr i).contDiff.comp h
  exact ⟨((c.fderiv_right (by simp : ∞+1 ≤ ∞)).clm_apply (contDiff_const (c := Euclidean.basis j))).continuous,
    (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_comp_subset (g := pr i) (map_zero _) φ)⟩

theorem laplacian_test {φ : Field} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    ContDiff ℝ ∞ (Euclidean.laplacian φ) ∧ HasCompactSupport (Euclidean.laplacian φ) :=
  ⟨(weights h).1.1,k.of_isClosed_subset (isClosed_tsupport _) (weights h).1.2⟩

/-- Testing the nonlinear momentum rate is a continuous scalar functional on spatial L². -/
theorem continuous_rate (ν : ℝ) {φ : Field} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) :
    Continuous (fun w : H => momentumRate ν (fun x => w x) φ) := by
  obtain ⟨⟨lap,sl⟩,kw⟩ := weights h
  have lin (i : Fin 2) : Continuous (fun w : H => ∫ x, w x i * Euclidean.laplacian φ x i) := by
    let C : X →L[ℝ] ℝ →L[ℝ] ℝ := mult.comp (pr i)
    let g (x : X) := Euclidean.laplacian φ x i
    have hg : Continuous g := (pr i).continuous.comp lap.continuous
    have kl : HasCompactSupport (Euclidean.laplacian φ) := k.of_isClosed_subset (isClosed_tsupport _) sl
    have kg : HasCompactSupport g := kl.comp_left (g := pr i) (map_zero (pr i))
    let m := hg.memLp_of_hasCompactSupport kg (p := 2) (μ := volume)
    let M := C.lpPairing (volume : Measure X) 2 2
    apply (M.continuous.clm_apply (continuous_const (y := m.toLp g))).congr
    intro w
    change M w (m.toLp g) = _
    rw [show M w (m.toLp g) = _ from C.lpPairing_eq_integral w (m.toLp g)]
    exact integral_congr_ae (m.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx]; rfl)
  have quad (i j : Fin 2) : Continuous (fun w : H => ∫ x, (w x i*w x j)*kernel φ i j x) := by
    let B : X →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.toSpanSingleton ℝ (pr j)).comp (pr i)
    let T := B.holderL (volume : Measure X) 2 2 1
    let Q (w : H) := T w w
    have cq : Continuous Q := T.continuous.clm_apply continuous_id
    let m := (kw i j).1.memLp_of_hasCompactSupport (k.of_isClosed_subset (isClosed_tsupport _) (kw i j).2) (p := ⊤) (μ := volume)
    let M := mult.lpPairing (volume : Measure X) 1 ⊤
    apply ((M.continuous.comp cq).clm_apply (continuous_const (y := m.toLp _))).congr
    intro w
    change M (Q w) (m.toLp _) = _
    rw [show M (Q w) (m.toLp _) = _ from mult.lpPairing_eq_integral _ _]
    apply integral_congr_ae
    filter_upwards [B.coeFn_holder (r := 1) w w,m.coeFn_toLp] with x hx hy
    change Q w x = _ at hx
    rw [hx,hy]
    rfl
  exact (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => quad i j))).add
    (continuous_const.mul (continuous_finsetSum _ (fun i _ => lin i)))

/-- The compact test and its derivatives only use the velocity on its support. -/
theorem rate_congr {ν : ℝ} {φ u w : Field} (h : ContDiff ℝ ∞ φ)
    (eq : ∀ᵐ x ∂volume.restrict (tsupport φ), u x = w x) : momentumRate ν u φ = momentumRate ν w φ := by
  obtain ⟨⟨_,sl⟩,kw⟩ := weights h
  have localEq := (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).mp eq
  have wt (g : X → ℝ) (sub : tsupport g ⊆ tsupport φ) (F : X → ℝ) :
      (∫ x, F (u x)*g x) = ∫ x, F (w x)*g x := by
    apply integral_congr_ae
    filter_upwards [localEq] with x hx
    by_cases mem : x ∈ tsupport φ
    · rw [hx mem]
    · simp [image_eq_zero_of_notMem_tsupport (f := g) (fun hg => mem (sub hg))]
  unfold momentumRate
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => wt _ (kw i j).2 (fun y => y i*y j))
  · congr 1
    exact Finset.sum_congr rfl (fun i _ => wt _ ((tsupport_comp_subset (g := pr i) (map_zero _) _).trans sl) (pr i))

/-- Strong convergence on the compact support of a fixed test suffices to pass its momentum rate. -/
theorem tendsto_rate {ι : Type} {q : Filter ι} {w : ι → H} {V : ι → Field} {U : H}
    (ν : ℝ) {φ : Field} (h : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (agree : ∀ᶠ n in q, ∀ᵐ x ∂volume.restrict (tsupport φ), w n x = V n x)
    (loc : Tendsto (fun n => PlanarCompactness.restrictLp k.measurableSet (w n)) q
      (𝓝 (PlanarCompactness.restrictLp k.measurableSet U))) :
    Tendsto (fun n => momentumRate ν (V n) φ) q (𝓝 (momentumRate ν (fun x => U x) φ)) := by
  let P := PlanarCompactness.restrictLp k.measurableSet
  have inside (z : H) : ∀ᵐ x ∂volume.restrict (tsupport φ), P z x = z x := by
    have eq : ∀ᵐ x ∂volume.restrict (tsupport φ), P z x = (tsupport φ).indicator (fun x => z x) x :=
      ae_restrict_of_ae ((Lp.memLp z).indicator k.measurableSet).coeFn_toLp
    filter_upwards [eq,ae_restrict_mem (μ := volume) k.measurableSet] with x hx hK
    exact hx.trans (Set.indicator_of_mem hK _)
  rw [← rate_congr (ν := ν) h (inside U)]
  apply (((continuous_rate ν h k).tendsto (P U)).comp loc).congr'
  filter_upwards [agree] with n hn
  apply rate_congr (ν := ν) (φ := φ) (u := fun x => P (w n) x) (w := V n) h
  filter_upwards [inside (w n), hn] with x hx hy
  exact hx.trans hy

#print axioms continuous_rate
#print axioms interval_integral_of_joint
end D1Transfer.TimeLimit