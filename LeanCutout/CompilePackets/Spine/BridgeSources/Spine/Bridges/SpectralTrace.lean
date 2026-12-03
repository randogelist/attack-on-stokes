import Spine.Bridges.WeakTime
import Mathlib.Topology.ContinuousMap.Compact

namespace AttackOnStokes.Bridges.SpectralTrace

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology InnerProductSpace

noncomputable section

/-- Physical time with the endpoint values continued outside the closed window. -/
def clipTime (T t : ℝ) : ℝ := max 0 (min t T)

theorem clipTime_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clipTime T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clipTime_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clipTime T t = t := by
  rw [clipTime, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clipTime (T : ℝ) : Continuous (clipTime T) :=
  continuous_const.max (continuous_id.min continuous_const)

def timeSq {H : Type*} [NormedAddCommGroup H] (T : ℝ) (u : ℝ → H) := ∫ r in Icc 0 T, ‖u r‖^2

private theorem int_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) (f : ℝ → E) :
    (∫ r in 0..T, f r) = ∫ r in Icc 0 T, f r := (intervalIntegral.integral_of_le hT).trans (setIntegral_congr_set Ioc_ae_eq_Icc)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem cauchy {T : ℝ} {x y : ℝ → H}
    (hx : MemLp x 2 (volume.restrict (Icc 0 T))) (hy : MemLp y 2 (volume.restrict (Icc 0 T))) :
    (∫ r in Icc 0 T, ‖x r‖ * ‖y r‖) ≤ Real.sqrt (timeSq T x) * Real.sqrt (timeSq T y) := by
  have hc : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq hc (by simpa using hx) (by simpa using hy)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, timeSq] using h

omit [CompleteSpace H] in
/-- The uniform-in-time energy estimate, before removal of a spectral cutoff. -/
theorem estimate {T : ℝ} (hT : 0 < T) {z v w : ℝ → H}
    (hz : AbsolutelyContinuousOnInterval z 0 T)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt (fun r => ‖z r‖^2) (2*⟪v r,w r⟫_ℝ) r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z t‖^2 ≤ timeSq T z / T + 2 * Real.sqrt (timeSq T v) * Real.sqrt (timeSq T w) := by
  let e (r : ℝ) := ‖z r‖^2
  have ha : AbsolutelyContinuousOnInterval e 0 T := by
    have H := StokesBand.ac_bilinear (innerSL ℝ) hz hz
    change AbsolutelyContinuousOnInterval (fun r => ⟪z r,z r⟫_ℝ) 0 T at H
    simpa only [real_inner_self_eq_norm_sq] using H
  have ec : ContinuousOn e (Icc 0 T) := (uIcc_of_le hT.le) ▸ ha.continuousOn
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.mpr hT.le⟩ ec
  have hav : e q ≤ timeSq T z / T := by
    apply (le_div_iff₀ hT).mpr
    have hi := intervalIntegral.integral_mono_on (μ := volume) (a:=0) (b:=T) hT.le
      (f := fun _ => e q) intervalIntegrable_const (ec.intervalIntegrable_of_Icc hT.le)
      (fun r hr => hmin hr)
    simpa [int_slab hT.le e,e,timeSq,mul_comm] using hi
  have hs : uIcc q t ⊆ uIcc 0 T := uIcc_subset_uIcc ((uIcc_of_le hT.le).symm ▸ hq) ((uIcc_of_le hT.le).symm ▸ ht)
  have hI := uIoc_subset_uIoc_of_uIcc_subset_uIcc hs
  have he : (∫ r in q..t, 2*⟪v r,w r⟫_ℝ) = e t - e q := by
    rw [← (ha.mono hs).integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with r hdr hr
    exact (hdr ((uIcc_of_le hT.le) ▸ hs (uIoc_subset_uIcc hr))).deriv.symm
  let b (r : ℝ) := 2*(‖v r‖*‖w r‖)
  have hi : IntervalIntegrable b volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((hv.norm.integrable_mul hw.norm).const_mul 2)
  have hpos (r : ℝ) : 0 ≤ b r := by dsimp [b]; positivity
  have hn := intervalIntegral.norm_integral_le_abs_of_norm_le (a:=q) (b:=t)
    (f:=fun r => 2*⟪v r,w r⟫_ℝ) (g:=b) (.of_forall (fun r => by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)))
    (hi.mono_set' hI)
  have hh := hn.trans (intervalIntegral.abs_integral_mono_interval hI (.of_forall hpos) hi)
  rw [he, Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall hT.le hpos),
    int_slab hT.le b] at hh
  change |e t - e q| ≤ ∫ r in Icc 0 T, 2 * (‖v r‖*‖w r‖) at hh
  rw [integral_const_mul] at hh
  have hc := cauchy hv hw
  change e t ≤ _
  linarith [le_abs_self (e t - e q)]

/-- In unweighted Hilbert coordinates the adjacent Sobolev inclusion is
multiplication by m⁻¹ᐟ² and the bounded-band reverse map by χ m¹ᐟ². -/
structure Scale (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  embed : H →L[ℝ] H
  cut : ℕ → H →L[ℝ] H
  raise : ℕ → H →L[ℝ] H
  factor : ∀ n x, raise n (embed x) = cut n x
  contraction : ∀ n x, ‖cut n x‖ ≤ ‖x‖
  strong : ∀ x, Tendsto (fun n => cut n x) atTop (𝓝 x)
  pairing : ∀ n x y, ⟪raise n x,cut n (embed y)⟫_ℝ = ⟪cut n x,cut n y⟫_ℝ
  pairing_sub : ∀ n m x y, ⟪raise n x-raise m x,cut n (embed y)-cut m (embed y)⟫_ℝ =
    ⟪cut n x-cut m x,cut n y-cut m y⟫_ℝ

variable (S : Scale H)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem timeSq_congr {T : ℝ} {a b : ℝ → H} (he : a =ᵐ[volume.restrict (Icc 0 T)] b) :
    timeSq T a = timeSq T b := by
  apply integral_congr_ae; filter_upwards [he] with r h; rw [h]

omit [CompleteSpace H] in
private theorem timeSq_cut {T : ℝ} {a : ℝ → H} (ha : MemLp a 2 (volume.restrict (Icc 0 T))) (n : ℕ) :
    timeSq T (fun r => S.cut n (a r)) ≤ timeSq T a := by
  have hc := (S.cut n).comp_memLp' ha
  apply integral_mono (hc.integrable_norm_pow (p:=2) (by decide)) (ha.integrable_norm_pow (p:=2) (by decide))
  intro r; exact pow_le_pow_left₀ (norm_nonneg _) (S.contraction n (a r)) _

omit [CompleteSpace H] in
private theorem timeSq_diff_tendsto {T : ℝ} {a : ℝ → H} (ha : MemLp a 2 (volume.restrict (Icc 0 T))) :
    Tendsto (fun nm : ℕ×ℕ => timeSq T (fun r => S.cut nm.1 (a r) - S.cut nm.2 (a r))) atTop (𝓝 0) := by
  let μ := volume.restrict (Icc 0 T)
  let f (nm : ℕ×ℕ) (r : ℝ) := ‖S.cut nm.1 (a r) - S.cut nm.2 (a r)‖^2
  have hm (nm : ℕ×ℕ) : AEStronglyMeasurable (f nm) μ :=
    (((S.cut nm.1).comp_memLp' ha).sub ((S.cut nm.2).comp_memLp' ha)).1.norm.pow 2
  have hb (nm : ℕ×ℕ) : ∀ᵐ r ∂μ, ‖f nm r‖ ≤ 4 * ‖a r‖^2 := .of_forall fun r => by
    dsimp only [f]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hk := (norm_sub_le _ _).trans (add_le_add (S.contraction nm.1 (a r)) (S.contraction nm.2 (a r)))
    calc
      _ ≤ (‖a r‖+‖a r‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hk _
      _ = _ := by ring
  have hh (r : ℝ) : Tendsto (fun nm : ℕ×ℕ => f nm r) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have H := ((S.strong (a r)).comp tendsto_fst).sub ((S.strong (a r)).comp tendsto_snd)
    simpa [f] using H.norm.pow 2
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=f) (f:=fun _ => 0) (fun r => 4*‖a r‖^2) (.of_forall hm) (.of_forall hb)
    ((ha.integrable_norm_pow (p:=2) (by decide)).const_mul 4) (.of_forall hh)
  simpa only [timeSq,f,μ,integral_zero] using hconv


/-- The trace for the three adjacent Hilbert coordinates. A trajectory is supplied
only a.e. in the higher space, with its distributional derivative in the lower. -/
theorem exists_trace {T : ℝ} (hT : 0 < T) {u v : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Icc 0 T))) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : WeakTime.WeakDerivativeOn T (fun r => S.embed (S.embed (u r))) v) :
    ∃ (z : ℕ → ℝ → H) (p : ℝ → H),
      (∀ n, AbsolutelyContinuousOnInterval (z n) 0 T ∧ z n =ᵐ[volume.restrict (Icc 0 T)] fun r => S.cut n (S.embed (u r))) ∧
      ContinuousOn p (Icc 0 T) ∧ p =ᵐ[volume.restrict (Icc 0 T)] (fun r => S.embed (u r)) ∧
      (∀ r ∈ Icc 0 T, ‖p r‖^2 ≤ timeSq T (fun r => S.embed (u r))/T + 2 * Real.sqrt (timeSq T v) * Real.sqrt (timeSq T u)) ∧
      ∀ p' : ℝ → H, ContinuousOn p' (Icc 0 T) → p' =ᵐ[volume.restrict (Icc 0 T)] (fun r => S.embed (u r)) →
        EqOn p' p (Icc 0 T) := by
  let μ := volume.restrict (Icc 0 T)
  let a (r : ℝ) := S.embed (u r)
  have ha : MemLp a 2 μ := S.embed.comp_memLp' hu
  have int {w : ℝ → H} (hw : MemLp w 2 μ) : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hw.integrable (by norm_num))
  obtain ⟨c,hy,hyEq,hyD⟩ := WeakTime.primitive_rep hT (int (S.embed.comp_memLp' ha)) (int hv) hweak
  let y (t : ℝ) := c + ∫ r in 0..t, v r
  let z (n : ℕ) (r : ℝ) := S.raise n (y r)
  have hz (n : ℕ) : AbsolutelyContinuousOnInterval (z n) 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (by
      exact (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval) hy
  have hze : ∀ᵐ r ∂μ, ∀ n, z n r = S.cut n (a r) := by
    filter_upwards [hyEq] with r hr n
    exact (congrArg (S.raise n) hr.symm).trans (S.factor _ _)
  have hzd (n : ℕ) : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt (z n) (S.raise n (v r)) r := by
    filter_upwards [hyD] with r hr h
    exact (S.raise n).hasFDerivAt.comp_hasDerivAt r (hr h)
  let diff (n m : ℕ) (w : ℝ → H) (r : ℝ) := S.cut n (w r) - S.cut m (w r)
  have dLp (n m : ℕ) {w : ℝ → H} (hw : MemLp w 2 μ) : MemLp (diff n m w) 2 μ :=
    ((S.cut n).comp_memLp' hw).sub ((S.cut m).comp_memLp' hw)
  have he (n m : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) :
      ‖z n r - z m r‖^2 ≤ timeSq T (diff n m a)/T + 2 * Real.sqrt (timeSq T (diff n m v)) * Real.sqrt (timeSq T (diff n m u)) := by
    have H := estimate hT ((hz n).sub (hz m)) (dLp n m hv) (dLp n m hu) (t:=r) (by
      filter_upwards [hzd n,hzd m,ae_imp_of_ae_restrict hze] with t dn dm he ht
      have hh := ((dn ht).sub (dm ht)).norm_sq
      apply hh.congr_deriv
      change 2 * ⟪z n t - z m t,S.raise n (v t) - S.raise m (v t)⟫_ℝ = _
      rw [he ht n, he ht m,real_inner_comm, S.pairing_sub]) hr
    exact H.trans_eq (by rw [timeSq_congr (b:=diff n m a) (by filter_upwards [hze] with t he using congrArg₂ (·-·) (he n) (he m))])
  let Z (n : ℕ) : C(Icc 0 T,H) := ⟨fun r => z n r, continuousOn_iff_continuous_domRestrict.mp ((uIcc_of_le hT.le) ▸ (hz n).continuousOn)⟩
  let bound (nm : ℕ×ℕ) := timeSq T (diff nm.1 nm.2 a)/T + 2 * Real.sqrt (timeSq T (diff nm.1 nm.2 v))* Real.sqrt (timeSq T (diff nm.1 nm.2 u))
  have hb : Tendsto bound atTop (𝓝 0) := by
    have ha' := timeSq_diff_tendsto S ha
    have hv' := timeSq_diff_tendsto S hv
    have hu' := timeSq_diff_tendsto S hu
    simpa [bound,diff] using (ha'.div_const T).add ((hv'.sqrt.const_mul 2).mul hu'.sqrt)
  have cz : CauchySeq Z := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply squeeze_zero (fun _ => dist_nonneg) (fun nm => ?_) (by simpa using hb.sqrt)
    apply (ContinuousMap.dist_le (Real.sqrt_nonneg (bound nm))).mpr
    intro x; rw [dist_eq_norm]
    exact (Real.le_sqrt (norm_nonneg _) (by
      unfold bound timeSq; positivity)).mpr (he nm.1 nm.2 x x.property)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete cz
  let time (r : ℝ) : Icc 0 T := ⟨clipTime T r, clipTime_mem hT.le r⟩
  let p' : ℝ → H := fun r => p (time r)
  have hp' : Continuous p' := p.continuous.comp ((continuous_clipTime T).subtype_mk _)
  have hpoint (r : ℝ) (hr : r ∈ Icc 0 T) : Tendsto (fun n => z n r) atTop (𝓝 (p' r)) := by
    have ht : time r = ⟨r, hr⟩ := Subtype.ext (clipTime_of_mem hr)
    dsimp only [p']; rw [ht]
    exact (continuous_eval_const (⟨r,hr⟩ : Icc 0 T)).continuousAt.tendsto.comp hp
  have hrep : p' =ᵐ[μ] a := by
    filter_upwards [hze,ae_restrict_mem measurableSet_Icc] with r he hr
    exact tendsto_nhds_unique (hpoint _ hr) ((S.strong _).congr (fun n => (he n).symm))
  refine ⟨z,p',fun n=>⟨hz n,hze.mono (fun _ he=>he n)⟩,hp'.continuousOn,hrep,?_,?_⟩
  · intro r hr
    apply le_of_tendsto_of_tendsto' ((hpoint r hr).norm.pow 2) tendsto_const_nhds
    intro n
    have hv' := (S.cut n).comp_memLp' hv
    have hu' := (S.cut n).comp_memLp' hu
    have HH := estimate hT (hz n) hv' hu' (t:=r) (by
      filter_upwards [hzd n,ae_imp_of_ae_restrict hze] with t hd he ht
      apply (hd ht).norm_sq.congr_deriv
      rw [he ht n,real_inner_comm,S.pairing]; rfl) hr
    rw [timeSq_congr (b:=fun r => S.cut n (a r)) (hze.mono (fun _ h => h n))] at HH
    apply HH.trans
    gcongr
    · exact timeSq_cut S ha n
    · exact timeSq_cut S hv n
    · exact timeSq_cut S hu n
  · intro f hf hfa
    apply Measure.eqOn_of_ae_eq (hfa.trans hrep.symm) hf hp'.continuousOn
    rw [interior_Icc,closure_Ioo hT.ne]

#print axioms exists_trace

end
end AttackOnStokes.Bridges.SpectralTrace

