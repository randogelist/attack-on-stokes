import Spine.Bridges.StokesInhomogeneous
import Spine.Bridges.M4_1T_Native
import Spine.Bridges.GraphInterpolation

namespace AttackOnStokes.Bridges.PeriodicInterpolation

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Interval InnerProductSpace Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem band_trace_bound {T ν : ℝ} (hT : 0 ≤ T) (hν : 0 < ν)
    (A : V →L[ℝ] V) (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ) {u v : ℝ → V}
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt u (v r) r)
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (gap : ∀ r ∈ Icc 0 T, ‖u r‖ ≤ ‖A (u r)‖) :
    StokesBand.energy A (u T) ≤ StokesBand.energy A (u 0) + (∫ r in 0..T, ‖v r + ν • A (u r)‖^2)/ν := by
  let I := ContinuousLinearMap.id ℝ V
  have bal := StokesBand.square_balance (ν:=ν) hT A hs hu hd hv
  have lower := StokesBand.square_balance (ν:=-ν) hT I (fun _ _ => rfl) hu hd hv
  have pos := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hT (fun r => sq_nonneg ‖v r + (-ν) • I (u r)‖)
  rw [lower] at pos
  simp only [I,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,neg_sq] at pos
  have cont : ContinuousOn u (Icc 0 T) := by simpa only [uIcc_of_le hT] using hu.continuousOn
  have hhigh : (∫ r in 0..T, ‖u r‖^2) ≤ ∫ r in 0..T, ‖A (u r)‖^2 :=
    intervalIntegral.integral_mono_on hT ((cont.norm.pow 2).intervalIntegrable_of_Icc hT)
      (((A.continuous.comp_continuousOn cont).norm.pow 2).intervalIntegrable_of_Icc hT)
      (fun r hr => pow_le_pow_left₀ (norm_nonneg _) (gap r hr) 2)
  rw [bal]; unfold StokesBand.energy
  rw [← sub_le_iff_le_add',le_div_iff₀ hν]
  nlinarith only [pos,mul_le_mul_of_nonneg_left hhigh (sq_nonneg ν)]

omit [CompleteSpace V] in
private theorem time_norm {T : ℝ} (f : StokesInverse.F V T) : ‖f‖^2 = ∫ r in Icc 0 T, ‖f r‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

variable (S : StokesInverse.Spectrum V)

private theorem sharp {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hmid : ∀ n a, StokesBand.energy (S.band n) (S.cut n (S.J a)) = ‖S.cut n a‖^2)
    (gap : ∀ n z, ‖S.cut n z‖ ≤ ‖S.band n (S.cut n z)‖)
    (x : StokesInverse.X S T) (p : ℝ → V)
    (hp : ∀ r ∈ Icc 0 T, S.J (p r) = S.J x.1.1 + ∫ q in 0..r, x.1.2.2 q)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖p t‖^2 ≤ ‖x.1.1‖^2+‖(StokesInverse.coords S ν x).2‖^2/ν := by
  let a := x.1.1; let u := x.1.2.1; let v := x.1.2.2; let f := (StokesInverse.coords S ν x).2
  let y (t : ℝ) := S.J a + ∫ r in 0..t, v r
  let G := ‖a‖^2+‖f‖^2/ν
  have he := (StokesGraph.mem_iff_primitive hT S.J a u v).mp x.2
  have hi : IntervalIntegrable (fun r => v r) volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    ((Lp.memLp v).integrable (by norm_num))
  have ha : AbsolutelyContinuousOnInterval y 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add (StokesBand.ac_integral hi)
  apply le_of_tendsto_of_tendsto' ((S.strong (p t)).norm.pow 2) tendsto_const_nhds
  intro n
  let z (r : ℝ) := S.cut n (y r)
  have hs : uIcc 0 t ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ ht)
  have hz : AbsolutelyContinuousOnInterval z 0 t :=
    StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by
      exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) (ha.mono hs)
  have hd : ∀ᵐ r, r ∈ Icc 0 t → HasDerivAt z (S.cut n (v r)) r := by
    filter_upwards [hi.ae_hasDerivAt_integral] with r hdr hr
    exact (S.cut n).hasFDerivAt.comp_hasDerivAt _ ((hdr (hs ((uIcc_of_le ht.1).symm ▸ hr)) 0 left_mem_uIcc).const_add _)
  have hv := ((S.cut n).comp_memLp v).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)
  have H := band_trace_bound ht.1 hν (S.band n) (S.symm n) hz hd hv (fun r _ => gap n (y r))
  have force : (∫ r in 0..t, ‖S.cut n (v r) + ν • S.band n (z r)‖^2) ≤ ‖f‖^2 := by
    have hh : (∫ r in 0..t, ‖S.cut n (v r) + ν • S.band n (z r)‖^2) = ∫ r in 0..t, ‖S.cut n (f r)‖^2 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict he,ae_imp_of_ae_restrict (StokesGraph.coordinates_force_ae S.J S.D ν x)] with r h hf hr
      have hr' : r ∈ Icc 0 T := (uIcc_of_le hT.le) ▸ hs (uIoc_subset_uIcc hr)
      change ‖S.cut n (v r) + ν • S.band n (S.cut n (y r))‖^2 = _
      rw [← show S.J (S.J (u r)) = y r from h hr',S.genProjected,show f r = v r + ν • S.D (u r) from hf hr',map_add,map_smul]
    rw [hh,time_norm,intervalIntegral.integral_of_le ht.1]
    apply le_trans (setIntegral_mono_set (s:=Ioc 0 t) (t:=Icc 0 T) (((S.cut n).comp_memLp f).integrable_norm_pow (p:=2) (by decide)) (.of_forall (fun _ => sq_nonneg _))
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)).eventuallyLE)
    apply integral_mono (((S.cut n).comp_memLp f).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp f).integrable_norm_pow (p:=2) (by decide))
    intro r; exact pow_le_pow_left₀ (norm_nonneg _) (S.contraction n (f r)) _
  have hz0 : z 0 = S.cut n (S.J a) := by simp [z,y]
  have hzt : z t = S.cut n (S.J (p t)) := by rw [hp t ht]
  rw [hzt,hz0,hmid,hmid] at H
  exact H.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (S.contraction n a) 2)
    (div_le_div_of_nonneg_right force hν.le))


set_option maxHeartbeats 600000 in
private theorem nativeSharp {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
    (gapM : ∀ n z, ‖P M n z‖ ≤ ‖A M true n (P M n z)‖) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u : StokesGraph.trajectories (J M) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖StokesEvaluation.trace (scale M) hT u t‖^2 ≤
      ‖u.1.1‖^2 + ‖(graphEquiv M true hT hν u).2‖^2/ν :=
  sharp (spectrum M true) hν hT (StokesInhomogeneous.energy_exact M)
    gapM u (StokesEvaluation.trace (scale M) hT u) (StokesEvaluation.trace_primitive (scale M) hT u) t ht

private theorem gap (d : ℕ) (n : ℕ) (x : H (periodic d false)) :
    let M := periodic d false
    ‖P M n x‖ ≤ ‖A M true n (P M n x)‖ := by
  let M := periodic d false
  change ‖(P M n x).1‖ ≤ ‖(A M true n (P M n x)).1‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multiplier_ae M (generator M true n) (P M n x),multiplier_ae M (cut M n) x] with ξ hA hP
  rw [hA]
  have hgap : 1 ≤ latticeEigen ξ := by simpa only [periodic,if_true,zero_add] using (periodic d true).one_le ξ
  have freq : wave M true ξ = latticeEigen ξ := by change 1 + latticeEigen ξ - 1 = _; ring
  by_cases hn : M.m ξ ≤ n
  · rw [norm_smul]; change ‖(P M n x).1 ξ‖ ≤ ‖(if M.m ξ ≤ n then wave M true ξ else 0 : ℝ)‖*_
    rw [if_pos hn,freq,Real.norm_of_nonneg (zero_le_one.trans hgap)]
    exact le_mul_of_one_le_left (norm_nonneg _) hgap
  · rw [hP]; simp [cut,hn]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- On the nonzero inhomogeneous torus lattice, λ≥1 sharpens the strong
trace bound to graph energy with factor one. Combined with the g²
smoothing budget this gives the registered √g interpolation constant. -/
theorem native_trace_bound {d : ℕ} {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u : StokesGraph.trajectories (J (periodic d false)) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖StokesEvaluation.trace (scale (periodic d false)) hT u t‖^2 ≤
      ‖u.1.1‖^2 + ‖(graphEquiv (periodic d false) true hT hν u).2‖^2/ν :=
  nativeSharp (periodic d false) (gap d) hT hν u ht

/-- The native L⁴ embedding in both periodic metrics, with the exact dossier
constant √g ν^(-1/4) and g=1 on the homogeneous mean-zero graph. -/
theorem periodic_embedding {d : ℕ} (h : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (u : GraphInterpolation.slab (periodic d h) T) :
    let M := periodic d h
    let G := GraphInterpolation.graphEnergy M (!h) hT hν u
    let c := Real.sqrt (PeriodicGraph.gapFactor h) * ν^(-(1/4:ℝ))
    IntegrableOn (fun t => GraphInterpolation.middleSize M u t^4) (Icc 0 T) ∧
      (∫ t in Icc 0 T, GraphInterpolation.middleSize M u t^4) ≤ c^4*G^2 := by
  let M := periodic d h
  let G := GraphInterpolation.graphEnergy M (!h) hT hν u
  let g := PeriodicGraph.gapFactor h
  let p := StokesEvaluation.trace (scale M) hT u
  have B := StokesGap.estimate (spectrum M (!h)) (PeriodicGraph.gap (d:=d) h) hν hT u p
    (StokesEvaluation.trace_primitive (scale M) hT u)
  change (∀ t ∈ Icc 0 T, ‖p t‖^2 ≤ g*G) ∧ ν*‖u.1.2.1‖^2 ≤ g^2*G at B
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : ‖p t‖^2 ≤ G := by
    cases h with
    | false => exact native_trace_bound hT hν u ht
    | true => simpa only [g,PeriodicGraph.gapFactor,if_true,one_mul] using B.1 t ht
  have hs : ‖u.1.2.1‖^2 ≤ g^2*G/ν := (le_div_iff₀ hν).mpr (by rw [mul_comm]; exact B.2)
  obtain ⟨i,hh⟩ := GraphInterpolation.fromBudgets M hT u (GraphInterpolation.graphEnergy_nonneg M (!h) hT hν u) ht hs
  refine ⟨i,hh.trans_eq ?_⟩
  have hg : 0 ≤ g := by cases h <;> simp [g,PeriodicGraph.gapFactor] <;> positivity
  change G*(g^2*G/ν) = (Real.sqrt g * ν^(-(1/4:ℝ)))^4*G^2
  rw [mul_pow,show -(1/4:ℝ) = (-1:ℝ)/4 by ring,GraphInterpolation.quarter ν hν.le,Real.rpow_neg_one]
  rw [show (Real.sqrt g)^4 = g^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hg] ]
  ring

#print axioms periodic_embedding
#print axioms native_trace_bound
end
end AttackOnStokes.Bridges.PeriodicInterpolation
