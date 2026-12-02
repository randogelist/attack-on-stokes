import Spine.Bridges.StokesEvaluation
import Spine.Bridges.StokesSpectrum

namespace AttackOnStokes.Bridges.StokesInhomogeneous
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable (S : StokesInverse.Spectrum V)

omit [CompleteSpace V] in
private theorem nt {T : ℝ} (f : StokesInverse.F V T) : ‖f‖^2 = ∫ r in Icc 0 T, ‖f r‖^2 := by
  rw [← real_inner_self_eq_norm_sq f,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem trace_bound {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hmid : ∀ n a, StokesBand.energy (S.band n) (S.cut n (S.J a)) = ‖S.cut n a‖^2)
    (x : StokesInverse.X S T) (p : ℝ → V)
    (hp : ∀ r ∈ Icc 0 T, S.J (p r) = S.J x.1.1 + ∫ q in 0..r, x.1.2.2 q)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖p t‖^2 ≤ (1+ν*t)*(‖x.1.1‖^2+‖(StokesInverse.coords S ν x).2‖^2/ν) := by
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
  have H := StokesBand.energy_bound ht.1 hν (S.band n) (S.symm n) (S.nonneg n) hz hd hv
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
  have hzt : z t = S.cut n (S.J (p t)) := by rw [hp t ht]
  rw [hzt,hz0,hmid,hmid] at H
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (S.contraction n a) 2)
    (div_le_div_of_nonneg_right force hν.le)) (by have := ht.1; positivity))

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

open StokesSpectrum

private theorem norm_sq (x : Field M) : ‖x‖^2 = ∫ ξ, ‖x ξ‖^2 ∂M.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- In Bessel coordinates 1+λ=m, hence the finite-band Stokes energy
on the lower space is exactly the projected middle-order norm. -/
theorem energy_exact (n : ℕ) (a : H M) :
    StokesBand.energy (A M true n) (P M n (J M a)) = ‖P M n a‖^2 := by
  let z := P M n (J M a)
  change ‖z.1‖^2 + ⟪z.1,(A M true n z).1⟫_ℝ = ‖(P M n a).1‖^2
  rw [norm_sq,L2.inner_def,norm_sq,← integral_add ((Lp.memLp z.1).integrable_norm_pow (p:=2) (by decide)) (L2.integrable_inner (𝕜 := ℝ) z.1 _)]
  apply integral_congr_ae
  filter_upwards [multiplier_ae M (generator M true n) z,multiplier_ae M (cut M n) (J M a),multiplier_ae M (lower M) a,
    multiplier_ae M (cut M n) a] with ξ hv hc hl hp
  rw [hv,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change ‖(P M n (J M a)).1 ξ‖^2 + _*‖(P M n (J M a)).1 ξ‖^2 = _
  rw [hc,hl,hp]
  have pos := zero_lt_one.trans_le (M.one_le ξ)
  by_cases hn : M.m ξ ≤ n
  · have ew : wave M true ξ = M.m ξ-1 := rfl
    simp only [generator,cut,lower,if_pos hn,one_smul,norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow,Real.sq_sqrt pos.le,ew]; field_simp; ring
  · simp [generator,cut,hn]

theorem native_bound {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (x : StokesGraph.trajectories (J M) T)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖StokesEvaluation.trace (scale M) hT x t‖^2 ≤
      (1+ν*t)*(‖x.1.1‖^2+‖(graphEquiv M true hT hν x).2‖^2/ν) :=
  trace_bound (spectrum M true) hν hT (energy_exact M) x _ (StokesEvaluation.trace_primitive (scale M) hT x) t ht

#print axioms native_bound

end
end AttackOnStokes.Bridges.StokesInhomogeneous
