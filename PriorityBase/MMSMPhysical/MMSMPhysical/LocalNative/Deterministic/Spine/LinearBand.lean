import MMSMPhysical.LocalNative.main
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.GCongr

/-!
D02. Bounded spectral bands on the real r7 Hilbert carrier.

The AC and exponential arguments adapt StokesBand, StokesHeat and
WR05C_L5_TRACE_Native from LeanCutout/CompilePackets/Spine/BridgeSources.
All multipliers below act on Chart.X. Everything is measured against
Chart.μ, including in the angular normalization.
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

section Hilbert

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ac_bilinear (B : E →L[ℝ] F →L[ℝ] G) {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun r => B (f r) (g r)) a b := by
  obtain ⟨C,hC⟩ := hf.exists_bound
  obtain ⟨D,hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul (‖B‖*C)).add (hf.const_mul (‖B‖*D)))
  · filter_upwards with I
    exact Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with I hI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he := hI.1 i hi
  let x := (I.2 i).1
  let y := (I.2 i).2
  calc
    dist (B (f x) (g x)) (B (f y) (g y)) ≤
        dist (B (f x) (g x)) (B (f x) (g y)) + dist (B (f x) (g y)) (B (f y) (g y)) :=
      dist_triangle _ _ _
    _ ≤ _ := by
      simp only [dist_eq_norm, ← map_sub, ← sub_apply]
      gcongr
      · exact ((B (f x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC x he.1) (norm_nonneg _))) (norm_nonneg _))
      · calc
          _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g y‖ :=
            ((B (f x - f y)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
          _ ≤ ‖B‖ * ‖f x - f y‖ * D := by gcongr; exact hD y he.2
          _ = _ := by ring

/-- The Bochner integral primitive of an L¹ function on a compact interval
is absolutely continuous in any complete normed space. -/
theorem ac_integral [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ∫ r in a..t, f r) a b := by
  let v (t : ℝ) := ∫ r in a..t, ‖f r‖
  have hv : AbsolutelyContinuousOnInterval v a b :=
    hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ,hd,h⟩ := hv ε hε
  refine ⟨δ,hd, fun I hI hδ => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h I hI hδ)⟩
  intro i hi
  have he := hI.1 i hi
  let x := (I.2 i).1
  let y := (I.2 i).2
  have ix : IntervalIntegrable f volume a x := hf.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc he.1))
  have iy : IntervalIntegrable f volume a y := hf.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc he.2))
  change dist (∫ r in a..x, f r) (∫ r in a..y, f r) ≤ dist (v x) (v y)
  dsimp only [v]
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left ix iy,
    intervalIntegral.integral_interval_sub_left ix.norm iy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm


section ODE

open NormedSpace
variable [CompleteSpace E]

def propagator (L : E →L[ℝ] E) (r : ℝ) : E →L[ℝ] E := exp (r • L)

private theorem prop_deriv (L : E →L[ℝ] E) (r : ℝ) :
    HasDerivAt (propagator L) (L * propagator L r) r :=
  hasDerivAt_exp_smul_const' L r

private theorem prop_contDiff (L : E →L[ℝ] E) : ContDiff ℝ 1 (propagator L) := by
  apply contDiff_one_iff_deriv.mpr
  have hd : Differentiable ℝ (propagator L) := fun r => (prop_deriv L r).differentiableAt
  refine ⟨hd, ?_⟩
  have he : deriv (propagator L) = fun r => L * propagator L r :=
    funext fun r => (prop_deriv L r).deriv
  rw [he]; exact continuous_const.mul hd.continuous

private theorem prop_cancel (L : E →L[ℝ] E) (r : ℝ) (x : E) :
    propagator L r (propagator (-L) r x) = x := by
  have h : Commute (r • L) (-(r • L)) := (Commute.refl _).neg_right
  have he := exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _) ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  simp only [add_neg_cancel, exp_zero] at he
  change (exp (r • L) * exp (r • -L)) x = x
  rw [smul_neg, ← he]; rfl

/-- The integrating factor acts on the entire bounded spectral band. -/
def path (L : E →L[ℝ] E) (a : E) (f : ℝ → E) (t : ℝ) : E :=
  propagator L t (a + ∫ r in 0..t, propagator (-L) r (f r))

private theorem prop_sub (L : E →L[ℝ] E) (t r : ℝ) (x : E) :
    propagator L t (propagator (-L) r x) = propagator L (t-r) x := by
  have hc : Commute (t • L) ((-r) • L) := by
    change (t • L) * ((-r) • L) = ((-r) • L) * (t • L)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]
  have he := exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  change (exp (t • L) * exp (r • -L)) x = exp ((t-r) • L) x
  rw [smul_neg, ← neg_smul, ← he, ← add_smul, sub_eq_add_neg]

theorem band_ode {T : ℝ} (hT : 0 ≤ T) (L : E →L[ℝ] E) (a : E) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    path L a f 0 = a ∧ AbsolutelyContinuousOnInterval (path L a f) 0 T ∧
      (∀ᵐ r, r ∈ Icc 0 T → HasDerivAt (path L a f) (f r + L (path L a f r)) r) ∧
      path L a f T = propagator L T a + ∫ r in 0..T, propagator L (T-r) (f r) := by
  let g (r : ℝ) := propagator (-L) r (f r)
  have hc := (prop_contDiff (-L)).continuous
  have hgf : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) :=
    (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hf.1)
  have hI : IntervalIntegrable g volume 0 T := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    apply ((hf.integrable (by norm_num)).norm.const_mul C).mono' hgf
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact ((propagator (-L) r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _))
  have ac := ac_integral hI
  have aca : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  refine ⟨by simp [path, propagator], ?_, ?_, ?_⟩
  · exact ac_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      (prop_contDiff L).contDiffOn.absolutelyContinuousOnInterval (aca.fun_add ac)
  · filter_upwards [hI.ae_hasDerivAt_integral] with r hr hmem
    have H := (prop_deriv L r).clm_apply ((hr ((uIcc_of_le hT).symm ▸ hmem)
      0 left_mem_uIcc).const_add a)
    apply H.congr_deriv
    change L (path L a f r) + propagator L r (propagator (-L) r (f r)) = _
    rw [prop_cancel, add_comm]
  · unfold path
    rw [map_add, ← (propagator L T).intervalIntegral_comp_comm hI]
    apply congrArg (propagator L T a + ·)
    apply intervalIntegral.integral_congr
    intro r _
    exact prop_sub L T r (f r)

end ODE

end Hilbert

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable (M : Chart d Ω)

def opExp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] V) : V →L[ℝ] V :=
  NormedSpace.exp L

private theorem series {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (L : V →L[ℝ] V) (x : V) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • (L^k) x) atTop (𝓝 (opExp L x)) := by
  let read := ContinuousLinearMap.apply ℝ V x
  have hh := read.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) L)
  simpa [opExp,read] using hh.tendsto_sum_nat

private theorem power_ae (L : M.X →L[ℝ] M.X) (g : Ω → ℝ)
    (hl : ∀ x : M.X, ∀ᵐ ξ ∂M.μ, (L x).1 ξ = g ξ • x.1 ξ) (x : M.X) (n : ℕ) :
    ∀ᵐ ξ ∂M.μ, ((L^n) x).1 ξ = (g ξ)^n • x.1 ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [ih,hl ((L^n) x)] with ξ hh he
    change (L ((L^n) x)).1 ξ = _
    rw [he,hh,smul_smul,pow_succ']

/-- The operator exponential of a bounded Fourier multiplier has the
scalar exponential symbol almost everywhere. -/
theorem exp_ae (L : M.X →L[ℝ] M.X) (g : Ω → ℝ)
    (hl : ∀ x : M.X, ∀ᵐ ξ ∂M.μ, (L x).1 ξ = g ξ • x.1 ξ) (x : M.X) :
    ∀ᵐ ξ ∂M.μ, (opExp L x).1 ξ = Real.exp (g ξ) • x.1 ξ := by
  let c (k : ℕ) := (k.factorial : ℝ)⁻¹
  let p (n : ℕ) : M.X := ∑ k ∈ Finset.range n, c k • (L^k) x
  let q (n : ℕ) (ξ : Ω) := ∑ k ∈ Finset.range n, c k * (g ξ)^k
  have hp (n : ℕ) : ∀ᵐ ξ ∂M.μ, (p n).1 ξ = q n ξ • x.1 ξ := by
    induction n with
    | zero =>
      have hz : (p 0).1 = 0 := by simp [p]
      filter_upwards [Lp.coeFn_zero (E := Fiber d) (p := 2) (μ := M.μ)] with ξ he
      simp only [q,Finset.range_zero,Finset.sum_empty,zero_smul,hz]; exact he
    | succ n ih =>
      have he : (p (n+1)).1 = (p n).1 + c n • ((L^n) x).1 := by simp [p,Finset.sum_range_succ]
      filter_upwards [ih,power_ae M L g hl x n,Lp.coeFn_smul (c n) ((L^n) x).1,
        Lp.coeFn_add (p n).1 (c n • ((L^n) x).1)] with ξ ih hd hs ha
      rw [he,ha]; change (p n).1 ξ + (c n • ((L^n) x).1) ξ = _
      rw [hs]; change (p n).1 ξ + c n • ((L^n) x).1 ξ = _
      rw [ih,hd,smul_smul,← add_smul]; congr 1; simp [q,Finset.sum_range_succ]
  have hc : Tendsto p atTop (𝓝 (opExp L x)) := series L x
  obtain ⟨ns,hns,ha⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_subtype_val.continuousAt.tendsto.comp hc)).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr hp] with ξ hval hpoly
  have hh : Tendsto (fun n => q n ξ) atTop (𝓝 (Real.exp (g ξ))) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (g ξ)).tendsto_sum_nat
  apply tendsto_nhds_unique hval
  exact ((hh.comp hns.tendsto_atTop).smul_const (x.1 ξ)).congr (fun n => (hpoly (ns n)).symm)


private theorem bmeas : Measurable M.bessel := by
  have hm := M.meas
  unfold Chart.bessel
  fun_prop

def cut (n : ℕ) : M.Symbol where
  g ξ := if M.bessel ξ ≤ n then 1 else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le (bmeas M) measurable_const)
    measurable_const measurable_const).aestronglyMeasurable) 1
    (.of_forall fun ξ => by split <;> simp)
  even ξ := by simp only [Chart.bessel, M.even]

def weight (n : ℕ) : M.Symbol where
  g ξ := if M.bessel ξ ≤ n then M.bessel ξ else 0
  mem := memLp_top_of_bound ((Measurable.ite (measurableSet_le (bmeas M) measurable_const)
    (bmeas M) measurable_const).aestronglyMeasurable) n
    (.of_forall fun ξ => by
      split
      · rw [Real.norm_of_nonneg (M.bessel_pos ξ).le]
        assumption
      · simp)
  even ξ := by simp only [Chart.bessel, M.even]

abbrev E (n : ℕ) := M.act (cut M n)
abbrev B (n : ℕ) := M.act (weight M n)

theorem e_ae (n : ℕ) (u : M.X) : ∀ᵐ ξ ∂M.μ,
    (E M n u).val ξ = (cut M n).g ξ • u.val ξ := M.act_ae _ _

theorem b_ae (n : ℕ) (u : M.X) : ∀ᵐ ξ ∂M.μ,
    (B M n u).val ξ = (weight M n).g ξ • u.val ξ := M.act_ae _ _

theorem contraction (n : ℕ) (u : M.X) : ‖E M n u‖ ≤ ‖u‖ :=
  (M.act_bound (cut M n) zero_le_one
    (fun ξ => by dsimp only [cut]; split <;> simp) u).trans_eq (one_mul _)

theorem strong (x : M.X) : Tendsto (fun n => E M n x) atTop (𝓝 x) := by
  let err (n : ℕ) (ξ : Ω) := if M.bessel ξ ≤ n then 0 else ‖x.1 ξ‖^2
  have h (n : ℕ) : ‖E M n x - x‖^2 = ∫ ξ, err n ξ ∂M.μ := by
    change ‖(E M n x).1 - x.1‖^2 = _
    rw [M.norm_sq]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (E M n x).1 x.1,e_ae M n x] with ξ he hc
    rw [he]; change ‖(E M n x).1 ξ - x.1 ξ‖^2 = _
    rw [hc]; by_cases hm : M.bessel ξ ≤ n <;> simp [cut,err,hm]
  have hconv := tendsto_integral_of_dominated_convergence (μ:=M.μ) (F:=err) (f:=fun _ => 0) (fun ξ => ‖x.1 ξ‖^2)
    (fun n => (StronglyMeasurable.ite (measurableSet_le (bmeas M) measurable_const) stronglyMeasurable_const ((Lp.stronglyMeasurable x.1).norm.pow 2)).aestronglyMeasurable) ((Lp.memLp x.1).integrable_norm_pow (p:=2) (by decide))
    (fun n => .of_forall fun ξ => by dsimp [err]; split <;> simp)
    (.of_forall fun ξ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈M.bessel ξ⌉₊] with n hn
      simp [err,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn)])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [integral_zero,Real.sqrt_zero,← h,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using he


theorem symm (g : M.Symbol) (x y : M.X) :
    ⟪M.act g x, y⟫_ℝ = ⟪x, M.act g y⟫_ℝ := by
  change ⟪(M.act g x).val, y.val⟫_ℝ = ⟪x.val, (M.act g y).val⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.act_ae g x, M.act_ae g y] with ξ hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]

theorem JB (n : ℕ) (u : M.X) : M.lower (B M n u) = E M n u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae (B M n u), b_ae M n u, e_ae M n u] with ξ hj hb he
  rw [hj,hb,he,smul_smul]
  by_cases hn : M.bessel ξ ≤ n <;> simp [weight,cut,hn,(M.bessel_pos ξ).ne']

theorem BJ (n : ℕ) (u : M.X) : B M n (M.lower u) = E M n u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [b_ae M n (M.lower u), M.lower_ae u, e_ae M n u] with ξ hb hj he
  rw [hb,hj,he,smul_smul]
  by_cases hn : M.bessel ξ ≤ n <;> simp [weight,cut,hn,(M.bessel_pos ξ).ne']

theorem nested {n m : ℕ} (h : n ≤ m) (u : M.X) : E M n (B M m u) = B M n u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [e_ae M n (B M m u), b_ae M m u, b_ae M n u] with ξ he hm hn
  rw [he,hm,hn]
  by_cases q : M.bessel ξ ≤ n
  · simp [cut, weight, q, q.trans (Nat.cast_le.mpr h)]
  · simp [cut, weight, q]

theorem nested₂ {n m : ℕ} (h : n ≤ m) (u : M.X) :
    E M n (B M m (B M m u)) = B M n (B M n u) := by
  rw [nested M h]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [b_ae M n (B M m u), b_ae M m u, b_ae M n (B M n u), b_ae M n u]
    with ξ he hm hf hn
  rw [he,hm,hf,hn]
  by_cases q : M.bessel ξ ≤ n
  · simp [weight, q, q.trans (Nat.cast_le.mpr h)]
  · simp [weight, q]

variable (ν : MMSM.RealViscosity)

/-- The generator off the band is irrelevant. This extension makes
the quadratic form identity hold for every vector. -/
def L (n : ℕ) : M.X →L[ℝ] M.X :=
  (-ν.val) • ((B M n).comp (B M n) - ContinuousLinearMap.id ℝ M.X)

theorem on_band {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x : M.X) :
    propagator (L M ν n) t (B M n x) = B M n (M.S ν t x) := by
  let A := t • L M ν n
  let g (ξ : Ω) := (t * (-ν.val)) * ((weight M n).g ξ ^ 2 - 1)
  have act (y : M.X) : ∀ᵐ ξ ∂M.μ, (A y).val ξ = g ξ • y.val ξ := by
    let u := (B M n (B M n y)).val - y.val
    change ∀ᵐ ξ ∂M.μ, (t • ((-ν.val) • u)) ξ = _
    filter_upwards [Lp.coeFn_smul t ((-ν.val) • u), Lp.coeFn_smul (-ν.val) u,
      Lp.coeFn_sub (B M n (B M n y)).val y.val, b_ae M n (B M n y), b_ae M n y]
      with ξ h1 h2 h3 h4 h5
    rw [h1,Pi.smul_apply,h2,Pi.smul_apply]
    dsimp only [u]
    rw [h3,Pi.sub_apply,h4,h5,smul_smul,smul_smul]
    dsimp only [g]
    rw [mul_smul (t * (-ν.val)),sub_smul,one_smul,pow_two]
  apply Subtype.ext
  apply Lp.ext
  change ∀ᵐ ξ ∂M.μ, (opExp A (B M n x)).val ξ = _
  filter_upwards [exp_ae M A g act (B M n x), b_ae M n x, b_ae M n (M.S ν t x),
    M.S_ae ν t x] with ξ he hb hc hs
  rw [he,hb,hc,hs]
  by_cases hn : M.bessel ξ ≤ n
  · have hg : g ξ = -(ν.val * max t 0 * M.ρ ξ ^ 2) := by
      simp only [g, weight, if_pos hn, max_eq_left ht]
      rw [Chart.bessel, Real.sq_sqrt (show 0 ≤ 1 + M.ρ ξ ^ 2 by positivity)]
      ring
    rw [hg,smul_comm]
  · simp [weight,hn]

theorem S_joint :
    Continuous (fun p : ℝ × M.X => M.S ν p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun q : ℝ × M.X => M.S ν q.1 q.2) (𝓝 p) (𝓝 (M.S ν p.1 p.2))
  let v (q : ℝ × M.X) := M.S ν q.1 (q.2 - p.2)
  have hz : Tendsto v (𝓝 p) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Continuous (fun q : ℝ × M.X => ‖q.2 - p.2‖) := by fun_prop
    apply squeeze_zero (fun q => norm_nonneg (v q)) (fun q => M.S_bound ν q.1 (q.2-p.2))
    simpa only [sub_self,norm_zero] using h.tendsto p
  have hc := ((M.S_strong ν p.2).comp continuous_fst).tendsto p
  simpa only [v,Function.comp_def,map_sub,sub_add_cancel,zero_add] using hz.add hc

variable {h : ℝ} (x : GraphState M.X h)

theorem raw_mem : MemLp (GraphState.raw ν x) 2 (slabMeasure h) :=
  (Lp.memLp x.snd).const_smul (Real.sqrt ν.val)

/-- Integrability of a shifted, contractive operator family on each prefix.
Keep the volume restriction and product measurability proof independent of
the graph carrier and its chosen L² representative. -/
private theorem kernel_prefix {V : Type} [NormedAddCommGroup V]
    (K : ℝ × V → V) (hc : Continuous K) (hb : ∀ s y, ‖K (s,y)‖ ≤ ‖y‖)
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (f : ℝ → V)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun r => K (t-r,f r)) volume 0 t := by
  have hr : MemLp f 2 (volume.restrict (Icc 0 t)) :=
    hf.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have hl : Continuous (fun r : ℝ => t - r) := continuous_const.sub continuous_id
  have hp : AEStronglyMeasurable (fun r => (t-r,f r)) (volume.restrict (Icc 0 t)) :=
    hl.aestronglyMeasurable.prodMk hr.1
  have hm : AEStronglyMeasurable (fun r => K (t-r,f r)) (volume.restrict (Icc 0 t)) :=
    hc.comp_aestronglyMeasurable hp
  have hi : Integrable f (volume.restrict (Icc 0 t)) := hr.integrable (by norm_num)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
  exact hi.norm.mono' hm (Filter.Eventually.of_forall fun r => hb (t-r) (f r))

theorem kernel {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    IntervalIntegrable (fun r => M.S ν (t-r) (GraphState.raw ν x r)) volume 0 t :=
  kernel_prefix (V := M.X) (fun p => M.S ν p.1 p.2)
    (S_joint M ν) (M.S_bound ν) ht (GraphState.raw ν x) (raw_mem M ν x)

def w (t : ℝ) := M.primitive ν x.fst (GraphState.raw ν x) t

def v (n : ℕ) := path (L M ν n) (E M n x.fst)
  (fun r => B M n (GraphState.raw ν x r))

def z (n : ℕ) (r : ℝ) := B M n (v M ν x n r)

/-- Duhamel's formula in the finite band, with the original L² force.
Both endpoints are included. -/
theorem v_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    v M ν x n t = B M n (w M ν x t) := by
  have hf := (raw_mem M ν x).mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have H := band_ode ht.1 (L M ν n) (E M n x.fst) ((B M n).comp_memLp' hf)
  unfold v
  apply H.2.2.2.trans
  rw [← BJ M n x.fst,on_band M ν ht.1,w,Chart.primitive,map_add,
    ← (B M n).intervalIntegral_comp_comm (kernel M ν x ht)]
  apply congrArg (B M n (M.S ν t (M.lower x.fst)) + ·)
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact on_band M ν (sub_nonneg.mpr hr.2) n (GraphState.raw ν x r)

theorem Jz (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    M.lower (z M ν x n t) = v M ν x n t := by
  rw [z, JB, v_eq M ν x n ht, nested M (le_refl n)]

end Band
end MMSMPhysical.LocalNative.Deterministic
end
