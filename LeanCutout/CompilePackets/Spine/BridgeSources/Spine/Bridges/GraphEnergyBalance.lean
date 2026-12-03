import Spine.Bridges.StokesEvaluation

namespace AttackOnStokes.Bridges.GraphEnergyBalance
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (R : SpectralTrace.Scale H)

/-- The Hilbert-triple chain rule through true endpoints. The argument allows
any equivalent continuous trace and uses only the native weak primitive. -/
theorem primitive {t : ℝ} (ht : 0 ≤ t) (a : H) (p u v : ℝ → H)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) (hv : MemLp v 2 (volume.restrict (Icc 0 t)))
    (pe : p =ᵐ[volume.restrict (Icc 0 t)] fun r => R.embed (u r))
    (prim : ∀ r ∈ Icc 0 t, R.embed (p r) = R.embed a + ∫ s in 0..r, v s) :
    ‖p t‖^2-‖a‖^2 = ∫ r in Icc 0 t, 2*⟪v r,u r⟫_ℝ := by
  let μ := volume.restrict (Icc 0 t)
  let y (r : ℝ) := R.embed a + ∫ s in 0..r, v s
  let z (n : ℕ) (r : ℝ) := R.raise n (y r)
  have he (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 t) : z n r = R.cut n (p r) :=
    (congrArg (R.raise n) (prim r hr).symm).trans (R.factor _ _)
  have h0 (n : ℕ) : z n 0 = R.cut n a := by simp [z,y,R.factor]
  have hi : IntervalIntegrable v volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hv.integrable (by norm_num))
  have hy : AbsolutelyContinuousOnInterval y 0 t :=
    ((contDiffOn_const (n:=1)).absolutelyContinuousOnInterval).add (StokesBand.ac_integral hi)
  have hze (n : ℕ) : ∀ᵐ r ∂μ, z n r = R.cut n (R.embed (u r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,pe] with r hr hp
    rw [he n r hr,hp]
  let F (n : ℕ) (r : ℝ) := 2*⟪R.cut n (v r),R.cut n (u r)⟫_ℝ
  have E (n : ℕ) : ‖R.cut n (p t)‖^2 - ‖R.cut n a‖^2 = ∫ r, F n r ∂μ := by
    have hz : AbsolutelyContinuousOnInterval (z n) 0 t :=
      StokesBand.ac_bilinear (ContinuousLinearMap.id ℝ (H →L[ℝ] H)) (by
        exact (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval) hy
    have H := StokesBand.ac_bilinear (innerSL ℝ) hz hz
    change AbsolutelyContinuousOnInterval (fun r => ⟪z n r,z n r⟫_ℝ) 0 t at H
    simp only [real_inner_self_eq_norm_sq] at H
    rw [← he n t (right_mem_Icc.mpr ht),← h0 n,← H.integral_deriv_eq_sub]
    change _ = ∫ r in Icc 0 t, F n r
    rw [← setIntegral_congr_set (f:=F n) Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le ht]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral,ae_imp_of_ae_restrict (hze n)] with r hd h hr
    have hmem : r ∈ uIcc 0 t := uIoc_subset_uIcc hr
    have dy : HasDerivAt y (v r) r := (hd hmem 0 left_mem_uIcc).const_add _
    have dz := ((R.raise n).hasFDerivAt.comp_hasDerivAt r dy).norm_sq
    change deriv (fun s => ‖z n s‖^2) r = F n r
    rw [show deriv (fun s => ‖z n s‖^2) r=2*⟪z n r,R.raise n (v r)⟫_ℝ from dz.deriv,h ((uIcc_of_le ht) ▸ hmem),real_inner_comm,R.pairing]
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((R.cut n).comp_memLp' hv).1.inner (𝕜:=ℝ) ((R.cut n).comp_memLp' hu).1).const_mul _
  have hb (n : ℕ) : ∀ᵐ r ∂μ, ‖F n r‖ ≤ 2*(‖v r‖*‖u r‖) := .of_forall fun r => by
    dsimp only [F]; rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (R.contraction _ _) (R.contraction _ _) (norm_nonneg _) (norm_nonneg _))) (by norm_num)
  have hlim (r : ℝ) : Tendsto (fun n => F n r) atTop (𝓝 (2*⟪v r,u r⟫_ℝ)) :=
    tendsto_const_nhds.mul ((R.strong _).inner (R.strong _))
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun r => 2*⟪v r,u r⟫_ℝ)
    (fun r => 2*(‖v r‖*‖u r‖)) (.of_forall hm) (.of_forall hb) ((hv.norm.integrable_mul hu.norm).const_mul 2) (.of_forall hlim)
  exact tendsto_nhds_unique (((R.strong _).norm.pow 2).sub ((R.strong _).norm.pow 2)) (hconv.congr fun n => (E n).symm)

/-- A bounded spatial multiplier that commutes with the adjacent embeddings
gives the exact weighted energy balance on every prefix of the weak graph. -/
theorem weighted {T : ℝ} (hT : 0<T) (x : StokesEvaluation.X R T) (Q : H →L[ℝ] H)
    (comm : ∀ y, R.embed (Q y) = Q (R.embed y)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖Q (StokesEvaluation.trace R hT x t)‖^2-‖Q x.1.1‖^2 =
      ∫ r in Icc 0 t, 2*⟪Q (x.1.2.2 r),Q (x.1.2.1 r)⟫_ℝ := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hu := (Lp.memLp x.1.2.1).mono_measure (Measure.restrict_mono hs le_rfl)
  have hv := (Lp.memLp x.1.2.2).mono_measure (Measure.restrict_mono hs le_rfl)
  apply primitive R ht.1 _ _ _ _ (Q.comp_memLp' hu) (Q.comp_memLp' hv)
  · filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) (StokesEvaluation.trace_ae R hT x)] with r he
    rw [he]; exact (comm _).symm
  · intro r hr
    rw [comm,StokesEvaluation.trace_primitive R hT x r (hs hr),map_add,comm]
    congr 1
    have H : IntervalIntegrable (fun s => x.1.2.2 s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ((hv.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hr.2) le_rfl)).integrable (by norm_num))
    exact (Q.intervalIntegral_comp_comm H).symm

#print axioms weighted
end
end AttackOnStokes.Bridges.GraphEnergyBalance