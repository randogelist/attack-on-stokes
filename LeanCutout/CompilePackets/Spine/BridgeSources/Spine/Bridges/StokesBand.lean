import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AttackOnStokes.Bridges.StokesBand

open Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace

noncomputable section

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

theorem band_ode {T : ℝ} (hT : 0 ≤ T) (L : E →L[ℝ] E) (a : E) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    path L a f 0 = a ∧ AbsolutelyContinuousOnInterval (path L a f) 0 T ∧
      ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt (path L a f) (f r + L (path L a f r)) r := by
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
  refine ⟨by simp [path, propagator], ?_, ?_⟩
  · exact ac_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
      (prop_contDiff L).contDiffOn.absolutelyContinuousOnInterval (aca.fun_add ac)
  · filter_upwards [hI.ae_hasDerivAt_integral] with r hr hmem
    have H := (prop_deriv L r).clm_apply ((hr ((uIcc_of_le hT).symm ▸ hmem)
      0 left_mem_uIcc).const_add a)
    apply H.congr_deriv
    change L (path L a f r) + propagator L r (propagator (-L) r (f r)) = _
    rw [prop_cancel, add_comm]

end ODE

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem cont_memLp {T : ℝ} {w : ℝ → H} (hw : ContinuousOn w (Icc 0 T)) :
    MemLp w 2 (volume.restrict (Icc 0 T)) :=
  (memLp_two_iff_integrable_sq_norm (hw.aestronglyMeasurable measurableSet_Icc)).mpr
    ((hw.norm.pow 2).integrableOn_compact isCompact_Icc)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem norm_sq_integrable {T : ℝ} (hT : 0 ≤ T) {w : ℝ → H}
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun r => ‖w r‖^2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hw.integrable_norm_pow (p := 2) (by decide))

omit [CompleteSpace H] in
private theorem ac_const (w : H) (T : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => w) 0 T :=
  (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval

omit [CompleteSpace H] in
private theorem ac_op {T : ℝ} (A : H →L[ℝ] H) {u : ℝ → H} (hu : AbsolutelyContinuousOnInterval u 0 T) :
    AbsolutelyContinuousOnInterval (fun r => A (u r)) 0 T :=
  ac_bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (by
    exact (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval) hu

omit [CompleteSpace H] in
/-- On every real Hilbert space, the exact forcing square controls both unshifted
time derivative and Laplacian. This identity has no spectral-gap hypothesis. -/
theorem square_balance {T ν : ℝ} (hT : 0 ≤ T) (A : H →L[ℝ] H)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    {u v : ℝ → H} (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt u (v r) r)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    (∫ r in 0..T, ‖v r + ν • A (u r)‖^2) =
      (∫ r in 0..T, ‖v r‖^2) + ν^2 * (∫ r in 0..T, ‖A (u r)‖^2) +
      ν * (⟪u T, A (u T)⟫_ℝ - ⟪u 0, A (u 0)⟫_ℝ) := by
  let K (r : ℝ) := ⟪u r, A (u r)⟫_ℝ
  have ha := ac_op A hu
  have hK : AbsolutelyContinuousOnInterval K 0 T := ac_bilinear (innerSL ℝ) hu ha
  have hA := norm_sq_integrable hT (cont_memLp ((uIcc_of_le hT) ▸ ha.continuousOn))
  change _ = _ + _ + ν * (K T - K 0)
  rw [← hK.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (norm_sq_integrable hT hv) (hA.const_mul _),
    ← intervalIntegral.integral_add ((norm_sq_integrable hT hv).add (hA.const_mul _)) (hK.intervalIntegrable_deriv.const_mul _)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with r hdr hr
  have dr := hdr ((Ioc_subset_Icc_self ((uIoc_of_le hT) ▸ hr)))
  have dd : HasDerivAt K (⟪u r, A (v r)⟫_ℝ + ⟪v r, A (u r)⟫_ℝ) r :=
    dr.inner ℝ (A.hasFDerivAt.comp_hasDerivAt r dr)
  have hcross : ⟪u r, A (v r)⟫_ℝ = ⟪v r, A (u r)⟫_ℝ := (hsym _ _).symm.trans (real_inner_comm _ _)
  rw [dd.deriv, hcross, norm_add_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring


omit [CompleteSpace H] in
/-- The low-frequency estimate retains the constant mode. Its proof
completes squares against a single endpoint-dependent vector. -/
theorem primitive_bound {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 < ν)
    {u v : ℝ → H} (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt u (v r) r)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    ‖u T‖^2 ≤ (1+ν*T) * (‖u 0‖^2 + (∫ r in 0..T, ‖v r‖^2) / ν) := by
  let c := 1 + ν*T
  have hc : 0 < c := by dsimp [c]; positivity
  let w := c⁻¹ • u T
  let p (r : ℝ) := ⟪u r, w⟫_ℝ
  have hp : AbsolutelyContinuousOnInterval p 0 T := ac_bilinear (innerSL ℝ) hu (ac_const w T)
  have dp : ∀ᵐ r, r ∈ Icc 0 T → deriv p r = ⟪v r,w⟫_ℝ := by
    filter_upwards [hd] with r hdr hr
    simpa [p] using ((hdr hr).inner ℝ (hasDerivAt_const r w)).deriv
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT
    (f := fun r => ‖v r - ν • w‖^2) (fun _ => sq_nonneg _)
  have ei : (∫ r in 0..T, ‖v r - ν • w‖^2) =
      (∫ r in 0..T, ‖v r‖^2) - (2*ν) * (p T - p 0) + T * (ν^2 * ‖w‖^2) := by
    rw [← hp.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (norm_sq_integrable hT hv) (hp.intervalIntegrable_deriv.const_mul _)]
    have hi : IntervalIntegrable (fun r => ‖v r‖ ^ 2 - (2*ν)*deriv p r) volume 0 T :=
      (norm_sq_integrable hT hv).sub (hp.intervalIntegrable_deriv.const_mul _)
    have hconst : (∫ _ : ℝ in 0..T, ν^2 * ‖w‖^2) = T * (ν^2 * ‖w‖^2) := by simp; ring
    rw [← hconst, ← intervalIntegral.integral_add hi intervalIntegrable_const]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [dp] with r dr hr
    rw [dr (Ioc_subset_Icc_self ((uIoc_of_le hT) ▸ hr)), norm_sub_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [ei] at hn
  have ha := sq_nonneg ‖u 0-w‖
  rw [norm_sub_sq_real] at ha
  change 0 ≤ ‖u 0‖^2 - 2*p 0 + ‖w‖^2 at ha
  have hh : 0 ≤ ν*‖u 0‖^2 + (∫ r in 0..T, ‖v r‖^2) - 2*ν*p T + ν*c*‖w‖^2 := by
    dsimp only [c]
    linarith [mul_nonneg hν.le ha]
  have hw : ‖w‖^2 = c⁻¹^2 * ‖u T‖^2 := by simp [w, norm_smul, mul_pow]
  have he : p T = c⁻¹ * ‖u T‖^2 := by simp [p,w,real_inner_smul_right]
  rw [he, hw] at hh
  change ‖u T‖^2 ≤ c * _
  field_simp [hc.ne', hν.ne'] at hh ⊢
  nlinarith


/-- The order-`s` energy written in the order-`s−1` Hilbert inner product. -/
def energy (A : H →L[ℝ] H) (x : H) := ‖x‖^2 + ⟪x,A x⟫_ℝ

omit [CompleteSpace H] in
theorem energy_bound {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (A : H →L[ℝ] H)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪x,A x⟫_ℝ)
    {u v : ℝ → H} (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt u (v r) r)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    energy A (u T) ≤ (1+ν*T) * (energy A (u 0) + (∫ r in 0..T, ‖v r + ν • A (u r)‖^2) / ν) := by
  have sq := square_balance (ν := ν) hT A hsym hu hd hv
  have lo := primitive_bound hT hν hu hd hv
  let k := ⟪u T, A (u T)⟫_ℝ
  let a := ∫ r in 0..T, ‖A (u r)‖^2
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg_of_forall hT (fun _ => sq_nonneg _)
  have hc : 0 ≤ 1 + ν*T := by positivity
  have hk : 0 ≤ ν*T*k := mul_nonneg (mul_nonneg hν.le hT) (hpos _)
  have hs : energy A (u 0) + (∫ r in 0..T, ‖v r + ν • A (u r)‖^2)/ν =
      ‖u 0‖^2 + (∫ r in 0..T, ‖v r‖^2) / ν + ν*a + k := by
    rw [sq]; dsimp only [energy,a,k]; field_simp; ring
  rw [hs]; change ‖u T‖^2 + k ≤ _
  linarith [mul_nonneg hc (mul_nonneg hν.le ha)]

omit [CompleteSpace H] in
theorem integrated_bound {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 < ν) (A : H →L[ℝ] H)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪x,A x⟫_ℝ)
    {u v : ℝ → H} (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt u (v r) r)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) :
    (∫ r in 0..T, ‖v r‖^2) / ν + ν * (∫ r in 0..T, ‖u r + A (u r)‖^2) ≤
      (1+ν*T)^2 * (energy A (u 0) + (∫ r in 0..T, ‖v r + ν • A (u r)‖^2) / ν) := by
  let μ (t : ℝ) := volume.restrict (Icc 0 t)
  let f (r : ℝ) := v r + ν • A (u r)
  let G (t : ℝ) := energy A (u 0) + (∫ r in 0..t, ‖f r‖^2)/ν
  have huc : ContinuousOn u (Icc 0 T) := (uIcc_of_le hT) ▸ hu.continuousOn
  have hac : ContinuousOn (fun r => A (u r)) (Icc 0 T) := A.continuous.comp_continuousOn huc
  have hmA := cont_memLp hac
  have hf : MemLp f 2 (μ T) := hv.add (hmA.const_smul ν)
  have gmono {r : ℝ} (hr : r ∈ Icc 0 T) : G r ≤ G T := by
    dsimp only [G]; gcongr
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hT]
    apply setIntegral_mono_set (norm_sq_integrable hT hf).1 (s := Ioc 0 r) (t := Ioc 0 T)
    · exact .of_forall fun _ => sq_nonneg _
    · exact Filter.Eventually.of_forall (fun _ => fun h => Ioc_subset_Ioc_right hr.2 h)
  have hE (r : ℝ) (hr : r ∈ Icc 0 T) : energy A (u r) ≤ (1+ν*r)*G T := by
    apply (energy_bound hr.1 hν A hsym hpos (hu.mono (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ hr))) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_left (gmono hr) (by nlinarith [mul_nonneg hν.le hr.1])
    · filter_upwards [hd] with r' dr hr'; exact dr ⟨hr'.1, hr'.2.trans hr.2⟩
    · exact hv.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl)
  have hs := square_balance (ν := ν) hT A hsym hu hd hv
  have hb : (∫ r in 0..T, ‖u r + A (u r)‖^2) ≤
      (∫ r in 0..T, ‖A (u r)‖^2) + 2 * ((T + ν*T^2/2)*G T) := by
    have hpoly : (∫ r in 0..T, (1+ν*r)*G T) = (T+ν*T^2/2)*G T := by
      have lin : IntervalIntegrable (fun r : ℝ => ν*r) volume 0 T := Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (f := fun _ => (1:ℝ)) intervalIntegrable_const lin, intervalIntegral.integral_const_mul]
      rw [integral_id]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring
    have hscaled : IntervalIntegrable (fun r => 2 * ((1+ν*r)*G T)) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← hpoly, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (norm_sq_integrable hT hmA)
        hscaled]
    apply intervalIntegral.integral_mono_on hT ((huc.add hac).norm.pow 2 |>.integrableOn_compact
        isCompact_Icc |> (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr)
      ((norm_sq_integrable hT hmA).add hscaled)
    intro r hr
    change ‖u r + A (u r)‖^2 ≤ _
    rw [norm_add_sq_real]
    have er := hE r hr
    dsimp only [energy] at er
    linarith [sq_nonneg ‖u r‖]
  change _ ≤ (1+ν*T)^2 * G T
  have hh : (∫ r in 0..T, ‖v r‖^2) / ν + ν * (∫ r in 0..T, ‖A (u r)‖^2) ≤ G T := by
    dsimp only [G, f,energy]; rw [hs]; field_simp; nlinarith [hpos (u T), sq_nonneg ‖u 0‖]
  linarith [mul_le_mul_of_nonneg_left hb hν.le]

end Energy

end
end AttackOnStokes.Bridges.StokesBand

