import Spine.Bridges.StokesGraph
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Banach

namespace AttackOnStokes.Bridges.StokesInverse

open MeasureTheory Set Filter
open scoped NNReal ENNReal Interval Topology InnerProductSpace

noncomputable section

abbrev F (V : Type*) [NormedAddCommGroup V] (T : ℝ) := StokesGraph.TimeField V T

/-- Bounded band identities for an unshifted positive Fourier generator. -/
structure Spectrum (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  J : V →L[ℝ] V
  D : V →L[ℝ] V
  cut : ℕ → V →L[ℝ] V
  band : ℕ → V →L[ℝ] V
  lift : ℕ → V →L[ℝ] V
  symm : ∀ n x y, ⟪band n x,y⟫_ℝ = ⟪x,band n y⟫_ℝ
  nonneg : ∀ n x, 0 ≤ ⟪x,band n x⟫_ℝ
  idem : ∀ n x, cut n (cut n x) = cut n x
  supported : ∀ n x, cut n (band n x) = band n x
  commute : ∀ n x, cut n (J x) = J (cut n x)
  lowerLift : ∀ n x, J (J (lift n x)) = cut n x
  genLift : ∀ n x, D (lift n x) = band n x
  genProjected : ∀ n x, band n (cut n (J (J x))) = cut n (D x)
  contraction : ∀ n x, ‖cut n x‖ ≤ ‖x‖
  strong : ∀ x, Tendsto (fun n => cut n x) atTop (𝓝 x)
  highBound : ∀ n x, ‖cut n x‖^2 ≤ ‖cut n (J (J x)) + band n (cut n (J (J x)))‖^2
  dataEnergy : ∀ n a, StokesBand.energy (band n) (cut n (J a)) ≤ 2*‖a‖^2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (S : Spectrum V)

omit [CompleteSpace V] in
private theorem time_norm {T : ℝ} (f : F V T) : ‖f‖^2 = ∫ r in Icc 0 T, ‖f r‖^2 := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

omit [CompleteSpace V] in
private theorem time_projection (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (f : F V T) :
    (∫ r in 0..T, ‖S.cut n (f r)‖^2) = ‖(S.cut n).compLp f‖^2 := by
  rw [time_norm,intervalIntegral.integral_of_le hT,setIntegral_congr_set (μ:=volume) Ioc_ae_eq_Icc]
  apply integral_congr_ae; filter_upwards [(S.cut n).coeFn_compLp f] with r h; rw [h]

omit [CompleteSpace V] in
theorem timeCut_tendsto {T : ℝ} (f : F V T) : Tendsto (fun n => (S.cut n).compLp f) atTop (𝓝 f) := by
  let e (n : ℕ) (r : ℝ) := ‖S.cut n (f r)-f r‖^2
  have he (n : ℕ) : ‖(S.cut n).compLp f-f‖^2 = ∫ r in Icc 0 T, e n r := by
    rw [time_norm]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((S.cut n).compLp f) f,(S.cut n).coeFn_compLp f] with r h h'
    rw [h]; change ‖(S.cut n).compLp f r-f r‖^2 = _; rw [h']
  have hp (n : ℕ) (r : ℝ) : ‖e n r‖ ≤ 4*‖f r‖^2 := by
    dsimp only [e]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖f r‖ + ‖f r‖)^2 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le (S.cut n (f r)) (f r)).trans (add_le_add (S.contraction n (f r)) le_rfl)) _
      _ = _ := by ring
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Icc 0 T)) (F:=e) (f:=fun _ => 0)
    (fun r => 4*‖f r‖^2) (fun n => (((S.cut n).comp_memLp f).sub (Lp.memLp f)).1.norm.pow 2)
    (((Lp.memLp f).integrable_norm_pow (p:=2) (by decide)).const_mul 4) (fun n => .of_forall (hp n))
    (.of_forall fun t => by simpa [e] using ((S.strong (f t)).sub_const (f t)).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa only [integral_zero,Real.sqrt_zero,← he,Real.sqrt_sq (norm_nonneg _),Function.comp_def] using hs

abbrev X (T : ℝ) := StokesGraph.trajectories (S.J) T
abbrev coords {T : ℝ} (ν : ℝ) := StokesGraph.coordinates (T:=T) S.J S.D ν

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
private theorem int_mem {T : ℝ} (hT : 0 ≤ T) (f : F V T) : IntervalIntegrable (fun r => f r) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((Lp.memLp f).integrable (by norm_num))

/-- Uniform finite-band maximal regularity of every native weak trajectory,
with the time derivative and actual high norm on the left side. -/
theorem finite_estimate_with_energy {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X S T) (n : ℕ) (E : ℝ)
    (energy : StokesBand.energy (S.band n) (S.cut n (S.J x.1.1)) ≤ E) :
    ‖(S.cut n).compLp x.1.2.2‖^2/ν + ν * ‖(S.cut n).compLp x.1.2.1‖^2 ≤
      (1+ν*T)^2*(E+‖(S.cut n).compLp (coords S ν x).2‖^2/ν) := by
  let a := x.1.1; let u := x.1.2.1; let v := x.1.2.2; let f := (coords S ν x).2
  let y (t : ℝ) := S.J a + ∫ r in 0..t, v r
  let z (t : ℝ) := S.cut n (y t)
  have he := (StokesGraph.mem_iff_primitive hT (S.J) a u v).mp x.2
  have hi := int_mem hT.le v
  have ha : AbsolutelyContinuousOnInterval y 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add (StokesBand.ac_integral hi)
  have hz : AbsolutelyContinuousOnInterval z 0 T := StokesBand.ac_bilinear
    (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) ha
  have hzd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (S.cut n (v r)) r := by
    filter_upwards [hi.ae_hasDerivAt_integral] with r h hr
    exact (S.cut n).hasFDerivAt.comp_hasDerivAt r ((h ((uIcc_of_le hT.le).symm ▸ hr) 0 left_mem_uIcc).const_add _)
  have hforce : ∀ᵐ r ∂volume.restrict (Icc 0 T), S.cut n (v r) + ν • S.band n (z r) = S.cut n (f r) := by
    filter_upwards [he,StokesGraph.coordinates_force_ae (S.J) (S.D) ν x] with r h hr
    change S.cut n (v r) + ν • S.band n (S.cut n (y r)) = S.cut n ((coords S ν x).2 r)
    rw [← show S.J (S.J (u r)) = y r from h,S.genProjected,hr,map_add,map_smul]
  have heq : (∫ r in 0..T, ‖S.cut n (v r) + ν • S.band n (z r)‖^2) = ∫ r in 0..T, ‖S.cut n (f r)‖^2 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hforce] with r h hr; rw [h (Ioc_subset_Icc_self ((uIoc_of_le hT.le) ▸ hr))]
  have hE := StokesBand.integrated_bound hT.le hν (S.band n) (S.symm n) (S.nonneg n) hz hzd ((S.cut n).comp_memLp v)
  have h0 : z 0 = S.cut n (S.J a) := by simp [z,y]
  have hhigh : (∫ r in 0..T, ‖S.cut n (u r)‖^2) ≤ ∫ r in 0..T, ‖z r + S.band n (z r)‖^2 := by
    have hc : ContinuousOn z (Icc 0 T) := (uIcc_of_le hT.le) ▸ hz.continuousOn
    have hzc : ContinuousOn (fun r => z r+S.band n (z r)) (Icc 0 T) := hc.add ((S.band n).continuous.comp_continuousOn hc)
    have i1 : IntervalIntegrable (fun r => ‖S.cut n (u r)‖^2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (((S.cut n).comp_memLp u).integrable_norm_pow (p:=2) (by decide))
    apply intervalIntegral.integral_mono_ae_restrict hT.le i1 ((hzc.norm.pow 2).intervalIntegrable_of_Icc hT.le)
    filter_upwards [he] with r hr
    change ‖S.cut n (u r)‖^2 ≤ ‖S.cut n (y r)+S.band n (S.cut n (y r))‖^2
    rw [← show S.J (S.J (u r)) = y r from hr]; exact S.highBound n (u r)
  change (∫ r in 0..T, ‖S.cut n (v r)‖^2)/ν + _ ≤ _ at hE
  rw [heq,h0] at hE
  change ‖(S.cut n).compLp v‖^2/ν + ν*‖(S.cut n).compLp u‖^2 ≤ (1+ν*T)^2*(E+‖(S.cut n).compLp f‖^2/ν)
  rw [← time_projection S n hT.le v,← time_projection S n hT.le u,← time_projection S n hT.le f]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hhigh hν.le)).trans
    (hE.trans (mul_le_mul_of_nonneg_left (add_le_add energy le_rfl) (sq_nonneg _)))

theorem finite_estimate {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X S T) (n : ℕ) :
    ‖(S.cut n).compLp x.1.2.2‖^2/ν + ν * ‖(S.cut n).compLp x.1.2.1‖^2 ≤
      (1+ν*T)^2*(2*‖x.1.1‖^2+‖(S.cut n).compLp (coords S ν x).2‖^2/ν) :=
  finite_estimate_with_energy S hT hν x n _ (S.dataEnergy n x.1.1)

theorem estimate_with_energy {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X S T) (E : ℝ)
    (energy : ∀ n, StokesBand.energy (S.band n) (S.cut n (S.J x.1.1)) ≤ E) :
    ‖x.1.2.2‖^2/ν + ν*‖x.1.2.1‖^2 ≤ (1+ν*T)^2*(E+‖(coords S ν x).2‖^2/ν) := by
  exact le_of_tendsto_of_tendsto'
    ((((timeCut_tendsto S x.1.2.2).norm.pow 2).div_const ν).add (((timeCut_tendsto S x.1.2.1).norm.pow 2).const_mul ν))
    (((((timeCut_tendsto S (coords S ν x).2).norm.pow 2).div_const ν).const_add _).const_mul _) (fun n => finite_estimate_with_energy S hT hν x n E (energy n))


theorem estimate {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : X S T) :
    ‖x.1.2.2‖^2/ν + ν*‖x.1.2.1‖^2 ≤ (1+ν*T)^2*(2*‖x.1.1‖^2+‖(coords S ν x).2‖^2/ν) :=
  estimate_with_energy S hT hν x _ (fun n => S.dataEnergy n x.1.1)

/-- The equation and trace control the full norm on the native space of
distributional trajectories. In particular its coordinate range is closed. -/
theorem inverse_lipschitz {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :
    ∃ K : ℝ≥0, AntilipschitzWith K (coords (T:=T) S ν) := by
  let β := (1+ν*T)^2*(2+ν⁻¹)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let K := max 1 (max (Real.sqrt (β/ν)) (Real.sqrt (ν*β)))
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨K,hK⟩,(coords S ν).antilipschitz_of_bound ?_⟩
  intro x
  let G := ‖coords S ν x‖
  let a := x.1.1; let v := x.1.2.2; let u := x.1.2.1; let f := (coords S ν x).2
  have ha : ‖a‖ ≤ G := le_max_left _ _
  have hf : ‖f‖ ≤ G := le_max_right _ _
  have hG : 0 ≤ G := norm_nonneg _
  have rhs : (1+ν*T)^2*(2*‖a‖^2+‖f‖^2/ν) ≤ β*G^2 := by
    calc
      _ ≤ (1+ν*T)^2*(2*G^2+G^2/ν) := by gcongr
      _ = _ := by dsimp only [β]; ring
  have hbound := (estimate S hT hν x).trans rhs
  have hu : ‖u‖ ≤ Real.sqrt (β/ν)*G := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
    rw [mul_pow,Real.sq_sqrt (div_nonneg hβ hν.le),div_mul_eq_mul_div]
    apply (le_div_iff₀ hν).mpr
    change ‖v‖^2/ν+ν*‖u‖^2 ≤ β*G^2 at hbound
    linarith [div_nonneg (sq_nonneg ‖v‖) hν.le]
  have hv : ‖v‖ ≤ Real.sqrt (ν*β)*G := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hν.le hβ)]
    have hl : ‖v‖^2/ν ≤ β*G^2 := by
      change ‖v‖^2/ν+ν*‖u‖^2 ≤ β*G^2 at hbound
      linarith [mul_nonneg hν.le (sq_nonneg ‖u‖)]
    nlinarith only [(div_le_iff₀ hν).mp hl]
  change max ‖a‖ (max ‖u‖ ‖v‖) ≤ K * G
  exact max_le (ha.trans (le_mul_of_one_le_left hG (le_max_left _ _)))
    (max_le (hu.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hG))
      (hv.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hG)))

/-- Solve the bounded-generator Bochner ODE with the actual cut trace and
forcing. Its range lies in the same frequency band, including at the endpoints. -/
theorem band_hits {T ν : ℝ} (hT : 0 < T) (n : ℕ) (a : V) (f : F V T) :
    ∃ x : X S T, coords S ν x = (S.cut n a,(S.cut n).compLp f) := by
  let g (r : ℝ) := S.cut n (f r)
  let aₙ := S.cut n (S.J a)
  let z := StokesBand.path ((-ν) • S.band n) aₙ g
  let v (r : ℝ) := g r - ν • S.band n (z r)
  have hg : MemLp g 2 (volume.restrict (Icc 0 T)) := (S.cut n).comp_memLp f
  obtain ⟨hz0,hz,hd⟩ := StokesBand.band_ode hT.le ((-ν) • S.band n) aₙ hg
  change z 0 = aₙ at hz0
  have hd' : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt z (v r) r := by simpa only [v,z,smul_apply,neg_smul,neg_apply,sub_eq_add_neg] using hd
  have hz' : AbsolutelyContinuousOnInterval z 0 T := hz
  have uc : ContinuousOn z (Icc 0 T) := (uIcc_of_le hT.le) ▸ hz'.continuousOn
  have hm {p : ℝ → V} (hp : ContinuousOn p (Icc 0 T)) : MemLp p 2 (volume.restrict (Icc 0 T)) :=
    (memLp_two_iff_integrable_sq_norm (hp.aestronglyMeasurable measurableSet_Icc)).mpr ((hp.norm.pow 2).integrableOn_compact isCompact_Icc)
  have hU : MemLp (fun r => S.lift n (z r)) 2 (volume.restrict (Icc 0 T)) := hm ((S.lift n).continuous.comp_continuousOn uc)
  have hv : MemLp v 2 (volume.restrict (Icc 0 T)) :=
    hg.sub ((hm ((S.band n).continuous.comp_continuousOn uc)).const_smul ν)
  let U := hU.toLp (fun r => S.lift n (z r)); let V' := hv.toLp v
  have vac : AbsolutelyContinuousOnInterval (fun r => S.cut n (z r)) 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) (by
      exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) hz'
  have dd : ∀ᵐ r, r ∈ uIcc 0 T → HasDerivAt (fun r => S.cut n (z r)-z r) 0 r := by
    filter_upwards [hd'] with r hdr hr
    have d := hdr ((uIcc_of_le hT.le) ▸ hr)
    apply (((S.cut n).hasFDerivAt.comp_hasDerivAt r d).sub d).congr_deriv
    simp only [v,g,map_sub,map_smul,S.idem,S.supported,sub_self]
  obtain ⟨c,hc⟩ := (vac.sub hz').const_of_ae_hasDerivAt_zero dd
  have h0 := hc 0 left_mem_uIcc
  change S.cut n (z 0)-z 0 = c at h0
  rw [hz0,show S.cut n aₙ = aₙ from S.idem _ _,sub_self] at h0
  have hs (r : ℝ) (hr : r ∈ Icc 0 T) : S.cut n (z r) = z r :=
    sub_eq_zero.mp ((hc r ((uIcc_of_le hT.le).symm ▸ hr)).trans h0.symm)
  have hmem : (S.cut n a,U,V') ∈ StokesGraph.trajectories S.J T := by
    rw [StokesGraph.mem_iff_primitive hT]
    filter_upwards [hU.coeFn_toLp,ae_restrict_mem measurableSet_Icc] with r hu hr
    change S.J (S.J (U r)) = _
    rw [hu,S.lowerLift,hs r hr,← S.commute]
    have hdr : ∀ᵐ t, t ∈ Icc 0 r → HasDerivAt z (V' t) t := by
      filter_upwards [hd',ae_imp_of_ae_restrict hv.coeFn_toLp] with t hd h ht
      have hh : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hr.2⟩
      change HasDerivAt z ((hv.toLp v) t) t
      rw [h hh]; exact hd hh
    have hrT : uIcc 0 r ⊆ uIcc 0 T := uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT.le).symm ▸ hr)
    have hvr := (int_mem hT.le V').mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc hrT)
    rw [WeakTime.integral_of_ac hr.1 (hz'.mono hrT) hvr hdr,hz0]; change _ = aₙ+(_-aₙ); abel
  let x : X S T := ⟨(S.cut n a,U,V'),hmem⟩
  refine ⟨x,Prod.ext rfl (Lp.ext ?_)⟩
  filter_upwards [StokesGraph.coordinates_force_ae S.J S.D ν x,hU.coeFn_toLp,hv.coeFn_toLp,
    (S.cut n).coeFn_compLp f] with t hf hU' hv' hpf
  rw [hf,hpf]; change V' t + ν • S.D (U t) = _
  rw [hU',hv',S.genLift]; exact sub_add_cancel _ _

theorem coordinate_bijective {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : Function.Bijective (coords (T:=T) S ν) := by
  obtain ⟨K,hK⟩ := inverse_lipschitz S hT hν
  refine ⟨hK.injective,fun y => ?_⟩
  have H := hK.isClosed_range (coords S ν).uniformContinuous
  exact H.mem_of_tendsto ((S.strong y.1).prodMk_nhds (timeCut_tendsto S y.2))
    (.of_forall fun n => band_hits S hT n y.1 y.2)

def equiv {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : X S T ≃L[ℝ] V × F V T :=
  ContinuousLinearEquiv.ofBijective (coords S ν) (LinearMap.ker_eq_bot.mpr (coordinate_bijective S hT hν).1)
    (LinearMap.range_eq_top.mpr (coordinate_bijective S hT hν).2)

theorem band_tendsto {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (a : V) (f : F V T) :
    Tendsto (fun n => (equiv S hT hν).symm (S.cut n a,(S.cut n).compLp f)) atTop (𝓝 ((equiv S hT hν).symm (a,f))) :=
  (equiv S hT hν).symm.continuousAt.tendsto.comp ((S.strong a).prodMk_nhds (timeCut_tendsto S f))

#print axioms coordinate_bijective
#print axioms band_tendsto

end
end AttackOnStokes.Bridges.StokesInverse
