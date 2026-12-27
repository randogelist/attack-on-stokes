import MMSMPhysical.LocalNative.main
import MMSMPhysical.LocalNative.Deterministic.Spine.LinearEstimate

/-!
D02. Limits of the true cutoffs. The single-band bound is sufficient:
for n ≤ m the n-th projection of the m-th approximation is exactly
the n-th approximation. Pythagoras then controls differences in both
the trace space and the slab space. The trace argument is pointwise
for every time, including the endpoints.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval Topology InnerProductSpace Nat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
namespace Band

private theorem nested_limit {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {u : ℕ → V} {C : ℝ}
    (bnd : ∀ n, ‖u n‖^2 ≤ C)
    (orth : ∀ n m, n ≤ m → ⟪u n,u m⟫_ℝ = ‖u n‖^2) :
    ∃ y, Tendsto u atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let s := Set.range (fun n => ‖u n‖^2)
  have bd : BddAbove s := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    exact bnd n
  have sup (n : ℕ) : ‖u n‖^2 ≤ sSup s := le_csSup bd ⟨n,rfl⟩
  have hx : ∃ N, sSup s - ε^2 < ‖u N‖^2 := by
    by_contra hn
    have H : sSup s ≤ sSup s - ε^2 := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n,rfl⟩
      exact le_of_not_gt fun h => hn ⟨n,h⟩
    linarith only [H,sq_pos_of_pos hε]
  obtain ⟨N,hN⟩ := hx
  have small (m n : ℕ) (hm : N ≤ m) (hmn : m ≤ n) : dist (u m) (u n) < ε := by
    have h₀ := sq_nonneg ‖u N - u m‖
    rw [norm_sub_sq_real,orth N m hm] at h₀
    rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hε.le,norm_sub_sq_real,orth m n hmn]
    linarith only [h₀,hN,sup n]
  refine ⟨N,?_⟩
  intro m hm n hn
  rcases le_total m n with h|h
  · exact small m n hm h
  · rw [dist_comm]; exact small n m hn h

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable (M : Chart d Ω) (ν : MMSM.RealViscosity)
variable {h : ℝ} (x : GraphState M.X h)

private theorem orthogonal {n : ℕ} {a b : M.X}
    (ha : E M n a = a) (hb : E M n b = a) :
    ⟪a,b⟫_ℝ = ‖a‖^2 := by
  calc
    _ = ⟪E M n a,b⟫_ℝ := by rw [ha]
    _ = ⟪a,E M n b⟫_ℝ := symm M (cut M n) a b
    _ = _ := by rw [hb,real_inner_self_eq_norm_sq]

theorem trace_limit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    ∃ a : M.X, Tendsto (fun n => v M ν x n t) atTop (𝓝 a) ∧ M.lower a = w M ν x t := by
  have ho (n m : ℕ) (hn : n ≤ m) :
      ⟪v M ν x n t,v M ν x m t⟫_ℝ = ‖v M ν x n t‖^2 := by
    rw [v_eq M ν x n ht,v_eq M ν x m ht]
    exact orthogonal M (nested M (le_refl n) _) (nested M hn _)
  obtain ⟨a,ha⟩ := nested_limit (u := fun n => v M ν x n t)
    (fun n => v_bound M ν x n ht) ho
  refine ⟨a,ha,?_⟩
  apply tendsto_nhds_unique ((M.lower.continuous.tendsto a).comp ha)
  exact (strong M (w M ν x t)).congr fun n => by
    change E M n (w M ν x t) = M.lower (v M ν x n t)
    rw [v_eq M ν x n ht,JB]

theorem upper_limit : ∃ y : Forcing M.X h, Tendsto (Z M ν x) atTop (𝓝 y) := by
  apply nested_limit (Z_bound M ν x)
  intro n m hn
  rw [← real_inner_self_eq_norm_sq (Z M ν x n),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Z_ae M ν x n,Z_ae M ν x m,
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=slabLength h))] with r h1 h2 hr
  rw [h1,h2,real_inner_self_eq_norm_sq,z,z,v_eq M ν x n hr,v_eq M ν x m hr]
  exact orthogonal M (nested₂ M (le_refl n) _) (nested₂ M hn _)

def high : Forcing M.X h := (upper_limit M ν x).choose

theorem modes : ∀ᵐ r ∂slabMeasure h, w M ν x r = M.lower (M.lower (high M ν x r)) := by
  have hy : Tendsto (Z M ν x) atTop (𝓝 (high M ν x)) := (upper_limit M ν x).choose_spec
  obtain ⟨ns,hns,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  filter_upwards [hp,ae_all_iff.mpr (Z_ae M ν x),
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=slabLength h))] with r hr he hmem
  have hJ : Tendsto (fun i => M.lower (M.lower (Z M ν x (ns i) r))) atTop
      (𝓝 (M.lower (M.lower (high M ν x r)))) :=
    (M.lower.continuous.tendsto _).comp ((M.lower.continuous.tendsto _).comp hr)
  refine tendsto_nhds_unique ?_ hJ
  exact ((strong M (w M ν x r)).comp hns.tendsto_atTop).congr fun i => by
    change E M (ns i) (w M ν x r) = M.lower (M.lower (Z M ν x (ns i) r))
    rw [he (ns i),Jz M ν x (ns i) hmem,v_eq M ν x (ns i) hmem,JB]

private theorem high_bound :
    ‖high M ν x‖ ≤ Real.sqrt (1 / (q ν (slabLength h) * ν.val)) * ‖x‖ := by
  have hy : Tendsto (Z M ν x) atTop (𝓝 (high M ν x)) := (upper_limit M ν x).choose_spec
  have hb : ‖high M ν x‖ ^ 2 ≤ ‖x‖^2 / (q ν (slabLength h) * ν.val) :=
    le_of_tendsto (hy.norm.pow 2) (.of_forall (Z_bound M ν x))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (div_nonneg zero_le_one
    (mul_nonneg (q_pos ν _).le ν.property.le)),one_div,mul_comm,← div_eq_mul_inv]
  exact hb


theorem w_add (y : GraphState M.X h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    w M ν (x+y) t = w M ν x t + w M ν y t := by
  have he : (∫ r in (0 : ℝ)..t, M.S ν (t-r) (GraphState.raw ν (x+y) r)) =
      (∫ r in (0 : ℝ)..t, M.S ν (t-r) (GraphState.raw ν x r)) +
        ∫ r in (0 : ℝ)..t, M.S ν (t-r) (GraphState.raw ν y r) := by
    rw [← intervalIntegral.integral_add (kernel M ν x ht) (kernel M ν y ht)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_add x.snd y.snd)] with r hxy hr
    have hr' : r ∈ Icc (0 : ℝ) (slabLength h) :=
      Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1) ▸ uIoc_subset_uIcc hr)
    change M.S ν (t-r) (Real.sqrt ν.val • (x.snd + y.snd) r) = _
    rw [hxy hr',Pi.add_apply,smul_add,map_add]
    rfl
  unfold w Chart.primitive
  rw [he,show (x+y).fst = x.fst + y.fst from rfl,map_add,map_add]
  abel

theorem w_smul (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    w M ν (c • x) t = c • w M ν x t := by
  have he : (∫ r in (0 : ℝ)..t, M.S ν (t-r) (GraphState.raw ν (c • x) r)) =
      c • ∫ r in (0 : ℝ)..t, M.S ν (t-r) (GraphState.raw ν x r) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_smul c x.snd)] with r hc hr
    have hr' : r ∈ Icc (0 : ℝ) (slabLength h) :=
      Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1) ▸ uIoc_subset_uIcc hr)
    change M.S ν (t-r) (Real.sqrt ν.val • (c • x.snd) r) = _
    rw [hc hr',Pi.smul_apply,smul_comm,map_smul]
    rfl
  unfold w Chart.primitive
  rw [he,show (c • x).fst = c • x.fst from rfl,map_smul,map_smul,smul_add]

/-- Linearity is tested after applying J twice, where one has the actual
Bochner primitive and no pointwise choice of a time representative. -/
def upperL (h : ℝ) : GraphState M.X h →ₗ[ℝ] Forcing M.X h where
  toFun := high M ν
  map_add' x y := by
    apply Lp.ext
    filter_upwards [modes M ν (x+y),modes M ν x,modes M ν y,
      Lp.coeFn_add (high M ν x) (high M ν y),
      ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=slabLength h))] with r ha hx hy he hr
    apply M.lower_inj
    apply M.lower_inj
    change M.lower (M.lower (high M ν (x+y) r)) =
      M.lower (M.lower ((high M ν x + high M ν y) r))
    rw [he,Pi.add_apply,map_add,map_add,← hx,← hy,← ha]
    exact w_add M ν x y hr
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [modes M ν (c • x),modes M ν x,Lp.coeFn_smul c (high M ν x),
      ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=slabLength h))] with r ha hx he hr
    apply M.lower_inj
    apply M.lower_inj
    change M.lower (M.lower (high M ν (c • x) r)) =
      M.lower (M.lower ((c • high M ν x) r))
    rw [he,Pi.smul_apply,map_smul,map_smul,← hx,← ha]
    exact w_smul M ν x c hr

def upper (h : ℝ) : GraphState M.X h →L[ℝ] Forcing M.X h :=
  (upperL M ν h).mkContinuous (Real.sqrt (1 / (q ν (slabLength h) * ν.val))) (high_bound M ν)

theorem projected_high (n : ℕ) :
    ∀ᵐ r ∂slabMeasure h, z M ν x n r = E M n (high M ν x r) := by
  filter_upwards [modes M ν x,
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=slabLength h))] with r hm hr
  rw [z,v_eq M ν x n hr,hm,BJ,← JB M n (M.lower _),BJ,nested M (le_refl n),BJ]

private theorem lower_bound (u : M.X) : ‖M.lower u‖ ≤ ‖u‖ := by
  apply le_trans _ (one_mul ‖u‖).le
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [M.lower_ae u] with ξ he
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (M.bessel_pos ξ).le)]
  exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (M.one_le_bessel ξ)) (norm_nonneg _)

private theorem work_bound {u y : ℝ → M.X} (f : ℝ → M.X) (r : ℝ) (hu : ‖u r‖ ≤ ‖y r‖) :
    ‖work ν M.lower u f r‖ ≤ 2 * (‖y r‖ * ‖f r‖) +
      (2 * ν.val) * (‖y r‖^2 + ‖y r‖^2) := by
  unfold work
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    Real.norm_of_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ν.property.le)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))) (by norm_num)
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) ν.property.le)
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (pow_le_pow_left₀ (norm_nonneg _) ((lower_bound M _).trans hu) 2)

/-- The upper limit is a single dominating L² function for all bands,
so dominated convergence applies to the work on any prefix. -/
theorem work_limit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    Tendsto (fun n => ∫ r in (0 : ℝ)..t,
        work ν M.lower (z M ν x n) (GraphState.raw ν x) r) atTop
      (𝓝 (∫ r in (0 : ℝ)..t, work ν M.lower (high M ν x) (GraphState.raw ν x) r)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hμ : μ ≤ slabMeasure h :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl
  let y := high M ν x
  let f := GraphState.raw ν x
  have hy : MemLp (fun r => y r) 2 μ := (Lp.memLp y).mono_measure hμ
  have hf : MemLp f 2 μ := (raw_mem M ν x).mono_measure hμ
  have hy₂ := hy.integrable_norm_pow (p:=2) (by decide)
  let G := fun r => 2 * (‖y r‖ * ‖f r‖) + (2 * ν.val) * (‖y r‖^2 + ‖y r‖^2)
  have hg : Integrable G μ :=
    ((hy.norm.integrable_mul hf.norm).const_mul 2).add ((hy₂.add hy₂).const_mul _)
  let F := fun n => work ν M.lower (z M ν x n) f
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hu := (z_mem M ν x n).mono_measure hμ
    have hi := hu.integrable_norm_pow (p := 2) (by decide)
    have hj := (M.lower.comp_memLp' hu).integrable_norm_pow (p := 2) (by decide)
    exact ((hu.1.inner (𝕜 := ℝ) hf.1).const_mul 2).sub
      ((hi.sub hj).aestronglyMeasurable.const_mul (2 * ν.val))
  have hb (n : ℕ) : ∀ᵐ r ∂μ, ‖F n r‖ ≤ G r := by
    filter_upwards [ae_mono hμ (projected_high M ν x n)] with r hr
    apply work_bound M ν (u := z M ν x n) (y := y) f r
    rw [hr]
    exact contraction M _ _
  have hc : ∀ᵐ r ∂μ, Tendsto (fun n => F n r) atTop (𝓝 (work ν M.lower y f r)) := by
    filter_upwards [ae_mono hμ (ae_all_iff.mpr (projected_high M ν x))] with r hr
    have ha : Tendsto (fun n => z M ν x n r) atTop (𝓝 (y r)) :=
      (strong M (y r)).congr (fun n => (hr n).symm)
    have hj := (M.lower.continuous.tendsto (y r)).comp ha
    exact (tendsto_const_nhds.mul (ha.inner tendsto_const_nhds)).sub
      (tendsto_const_nhds.mul ((ha.norm.pow 2).sub (hj.norm.pow 2)))
  simp only [intervalIntegral.integral_of_le ht.1]
  exact tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F)
    (f:=work ν M.lower y f) G hm hg hb hc

theorem full_energy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    ‖M.solve ν x.fst (GraphState.raw ν x) t‖^2 = ‖x.fst‖^2 +
      ∫ r in (0 : ℝ)..t, work ν M.lower (high M ν x) (GraphState.raw ν x) r := by
  obtain ⟨a,ha,he⟩ := trace_limit M ν x ht
  rw [M.solve_of_eq ν he.symm]
  apply tendsto_nhds_unique (ha.norm.pow 2)
  exact (((strong M x.fst).norm.pow 2).add (work_limit M ν x ht)).congr
    fun n => (energy M ν x n ht).symm

end Band

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

/-- D02 for the native chart. No spatial-product or pressure assumption
enters the linear evolution. -/
def linearEstimates (M : Chart d Ω) (ν : MMSM.RealViscosity) : LinearEstimates M ν where
  upper := Band.upper M ν
  range := by
    intro h x t ht
    obtain ⟨a,_,ha⟩ := Band.trace_limit M ν x ht
    exact ⟨a,ha⟩
  modes h x := Band.modes M ν x
  energy h x t ht := Band.full_energy M ν x ht

end MMSMPhysical.LocalNative.Deterministic
end
