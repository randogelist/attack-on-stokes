import Spine.Bridges.StokesInverse

namespace AttackOnStokes.Bridges.StokesGap

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (S : StokesInverse.Spectrum V)

/-- The physical spectral gap contributes once in the trace and twice in
the integrated higher-order estimate. -/
structure Bounds (C : ℝ) : Prop where
  positive : 0 ≤ C
  trace : ∀ n p, ‖S.cut n p‖^2 ≤ C * ⟪S.cut n (S.J p), S.band n (S.cut n (S.J p))⟫_ℝ
  data : ∀ n a, ⟪S.cut n (S.J a),S.band n (S.cut n (S.J a))⟫_ℝ ≤ ‖a‖^2
  high : ∀ n u, ‖S.cut n u‖^2 ≤ C^2 * ‖S.band n (S.cut n (S.J (S.J u)))‖^2

omit [CompleteSpace V] in
private theorem nt {T : ℝ} (f : StokesInverse.F V T) : ‖f‖^2 = ∫ r in Icc 0 T, ‖f r‖^2 := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem estimate {C ν T : ℝ} (hb : Bounds S C) (hν : 0 < ν) (hT : 0 < T)
    (x : StokesInverse.X S T) (p : ℝ → V)
    (hp : ∀ r ∈ Icc 0 T, S.J (p r) = S.J x.1.1 + ∫ q in 0..r, x.1.2.2 q) :
    let G := ‖x.1.1‖^2 + ‖(StokesInverse.coords S ν x).2‖^2/ν
    (∀ t ∈ Icc 0 T, ‖p t‖^2 ≤ C*G) ∧ ν*‖x.1.2.1‖^2 ≤ C^2*G := by
  let a := x.1.1; let u := x.1.2.1; let v := x.1.2.2; let f := (StokesInverse.coords S ν x).2
  let y (t : ℝ) := S.J a + ∫ r in 0..t, v r
  let G := ‖a‖^2+‖f‖^2/ν
  have he := (StokesGraph.mem_iff_primitive hT S.J a u v).mp x.2
  have hi : IntervalIntegrable (fun r => v r) volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    ((Lp.memLp v).integrable (by norm_num))
  have ha : AbsolutelyContinuousOnInterval y 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add (StokesBand.ac_integral hi)
  have heq (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ⟪S.cut n (y t), S.band n (S.cut n (y t))⟫_ℝ + ν*(∫ r in 0..t, ‖S.band n (S.cut n (y r))‖^2) ≤ G := by
    let z (r : ℝ) := S.cut n (y r)
    have hs : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ ht)
    have hz : AbsolutelyContinuousOnInterval z 0 t :=
      StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by
        exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) (ha.mono hs)
    have hd : ∀ᵐ r, r ∈ Icc 0 t → HasDerivAt z (S.cut n (v r)) r := by
      filter_upwards [hi.ae_hasDerivAt_integral] with r hdr hr
      exact (S.cut n).hasFDerivAt.comp_hasDerivAt _ ((hdr (hs ((uIcc_of_le ht.1).symm ▸ hr)) 0 left_mem_uIcc).const_add _)
    have hv := ((S.cut n).comp_memLp v).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
    have H := StokesBand.square_balance (ν:=ν) ht.1 (S.band n) (S.symm n) hz hd hv
    have force : (∫ r in 0..t, ‖S.cut n (v r) + ν • S.band n (z r)‖^2) ≤ ‖f‖^2 := by
      have hh : (∫ r in 0..t, ‖S.cut n (v r) + ν • S.band n (z r)‖^2) = ∫ r in 0..t, ‖S.cut n (f r)‖^2 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [ae_imp_of_ae_restrict he,ae_imp_of_ae_restrict (StokesGraph.coordinates_force_ae S.J S.D ν x)] with r h hf hr
        have hr' : r ∈ Icc 0 T := (uIcc_of_le hT.le) ▸ hs (uIoc_subset_uIcc hr)
        change ‖S.cut n (v r) + ν • S.band n (S.cut n (y r))‖^2 = _
        rw [← show S.J (S.J (u r)) = y r from h hr',S.genProjected,show f r = v r + ν • S.D (u r) from hf hr',map_add,map_smul]
      rw [hh,nt,intervalIntegral.integral_of_le ht.1]
      apply le_trans (setIntegral_mono_set (s:=Ioc 0 t) (t:=Icc 0 T) (((S.cut n).comp_memLp f).integrable_norm_pow (p:=2) (by decide)) (.of_forall (fun _ => sq_nonneg _))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallyLE)
      apply integral_mono (((S.cut n).comp_memLp f).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp f).integrable_norm_pow (p:=2) (by decide))
      intro r; exact pow_le_pow_left₀ (norm_nonneg _) (S.contraction n (f r)) _
    have hz0 : z 0 = S.cut n (S.J a) := by simp [z,y]
    rw [H,hz0] at force
    have non := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht.1 (fun r => sq_nonneg ‖S.cut n (v r)‖)
    change ⟪z t,S.band n (z t)⟫_ℝ + ν*(∫ r in 0..t, ‖S.band n (z r)‖^2) ≤ ‖a‖^2 + ‖f‖^2/ν
    field_simp; nlinarith only [force,non,mul_le_mul_of_nonneg_left (hb.data n a) hν.le]
  constructor
  · intro t ht
    apply le_of_tendsto_of_tendsto' ((S.strong (p t)).norm.pow 2) tendsto_const_nhds
    intro n
    have h := hb.trace n (p t)
    rw [hp t ht] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ hb.positive)
    have non := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ht.1 (fun r => sq_nonneg ‖S.band n (S.cut n (y r))‖)
    linarith [heq n ht,mul_nonneg hν.le non]
  · apply le_of_tendsto_of_tendsto' (((StokesInverse.timeCut_tendsto S u).norm.pow 2).const_mul ν) tendsto_const_nhds
    intro n
    have h := heq n (right_mem_Icc.mpr hT.le)
    have hpos := S.nonneg n (S.cut n (y T))
    have hA : ν*(∫ r in 0..T, ‖S.band n (S.cut n (y r))‖^2) ≤ G := by linarith
    have hu : ‖(S.cut n).compLp u‖^2 ≤ C^2*(∫ r in 0..T, ‖S.band n (S.cut n (y r))‖^2) := by
      rw [nt,intervalIntegral.integral_of_le hT.le,setIntegral_congr_set (μ:=volume) Ioc_ae_eq_Icc,← integral_const_mul]
      have hc : ContinuousOn (fun r => S.band n (S.cut n (y r))) (Icc 0 T) :=
        (S.band n).continuous.comp_continuousOn ((S.cut n).continuous.comp_continuousOn (ha.continuousOn.mono (by rw [uIcc_of_le hT.le])))
      have hi' : IntegrableOn (fun r => C^2*‖S.band n (S.cut n (y r))‖^2) (Icc 0 T) volume :=
        (continuousOn_const.mul (hc.norm.pow 2)).integrableOn_compact isCompact_Icc
      apply integral_mono_ae ((Lp.memLp ((S.cut n).compLp u)).integrable_norm_pow (p:=2) (by decide)) hi'
      filter_upwards [he,(S.cut n).coeFn_compLp u] with r hr hcut
      rw [hcut]; change _ ≤ C^2 * ‖S.band n (S.cut n (y r))‖^2
      rw [← show S.J (S.J (u r)) = y r from hr]; exact hb.high n (u r)
    change ν*‖(S.cut n).compLp u‖^2 ≤ C^2*G
    nlinarith only [mul_le_mul_of_nonneg_left hu hν.le,mul_le_mul_of_nonneg_left hA (sq_nonneg C)]

end
end AttackOnStokes.Bridges.StokesGap
