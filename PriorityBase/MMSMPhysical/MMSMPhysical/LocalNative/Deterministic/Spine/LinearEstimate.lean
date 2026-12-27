import MMSMPhysical.LocalNative.Deterministic.Spine.LinearBand

/-!
D02. Exact work on every closed prefix and the uniform, shifted
estimate for the actual graph state. The estimate uses the r7 raw
force, so the viscosity factor is already present in the state norm.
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

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable (M : Chart d Ω) (ν : MMSM.RealViscosity)
variable {h : ℝ} (x : GraphState M.X h)

theorem v_zero (n : ℕ) : v M ν x n 0 = E M n x.fst :=
  (band_ode (length_pos h).le (L M ν n) (E M n x.fst)
    ((B M n).comp_memLp' (raw_mem M ν x))).1

theorem v_ac (n : ℕ) : AbsolutelyContinuousOnInterval (v M ν x n) 0 (slabLength h) :=
  (band_ode (length_pos h).le (L M ν n) (E M n x.fst)
    ((B M n).comp_memLp' (raw_mem M ν x))).2.1

theorem z_mem (n : ℕ) : MemLp (z M ν x n) 2 (slabMeasure h) := by
  have hc : ContinuousOn (z M ν x n) (Icc 0 (slabLength h)) := by
    rw [← uIcc_of_le (length_pos h).le]
    exact (B M n).continuous.comp_continuousOn (v_ac M ν x n).continuousOn
  exact (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable measurableSet_Icc)).mpr
    ((hc.norm.pow 2).integrableOn_compact isCompact_Icc)

def Z (n : ℕ) : Forcing M.X h := (z_mem M ν x n).toLp (z M ν x n)

theorem Z_ae (n : ℕ) : (Z M ν x n : ℝ → M.X) =ᵐ[slabMeasure h] z M ν x n :=
  (z_mem M ν x n).coeFn_toLp

theorem Z_sq (n : ℕ) :
    ‖Z M ν x n‖ ^ 2 = ∫ r in (0 : ℝ)..slabLength h, ‖z M ν x n r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (Z M ν x n),L2.inner_def,
    intervalIntegral.integral_of_le (length_pos h).le,
    setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc]
  apply integral_congr_ae
  filter_upwards [Z_ae M ν x n] with r hr
  rw [real_inner_self_eq_norm_sq,hr]

private theorem rhs (n : ℕ) (u f : M.X) :
    2 * ⟪u,B M n f + L M ν n u⟫_ℝ =
      2 * ⟪B M n u,f⟫_ℝ - 2*ν.val * (‖B M n u‖^2 - ‖u‖^2) := by
  have hs (a b : M.X) : ⟪B M n a,b⟫_ℝ = ⟪a,B M n b⟫_ℝ := symm M _ a b
  change 2 * ⟪u,B M n f + (-ν.val) • (B M n (B M n u) - u)⟫_ℝ = _
  rw [inner_add_right,real_inner_smul_right,inner_sub_right,
    ← hs u f, ← hs u (B M n u),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  ring

theorem energy_ac (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun r => ‖v M ν x n r‖^2) 0 (slabLength h) := by
  have H := ac_bilinear (innerSL ℝ) (v_ac M ν x n) (v_ac M ν x n)
  change AbsolutelyContinuousOnInterval
    (fun r => ⟪v M ν x n r,v M ν x n r⟫_ℝ) 0 (slabLength h) at H
  simpa only [real_inner_self_eq_norm_sq] using H

theorem energy_deriv (n : ℕ) :
    ∀ᵐ r, r ∈ Icc 0 (slabLength h) →
      HasDerivAt (fun t => ‖v M ν x n t‖^2)
        (work ν M.lower (z M ν x n) (GraphState.raw ν x) r) r := by
  have hd := (band_ode (length_pos h).le (L M ν n) (E M n x.fst)
    ((B M n).comp_memLp' (raw_mem M ν x))).2.2.1
  filter_upwards [hd] with r hr hmem
  have dr : HasDerivAt (v M ν x n)
      (B M n (GraphState.raw ν x r) + L M ν n (v M ν x n r)) r := hr hmem
  apply dr.norm_sq.congr_deriv
  rw [rhs,work,Jz M ν x n hmem]
  rfl

theorem energy (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    ‖v M ν x n t‖^2 = ‖E M n x.fst‖^2 +
      ∫ r in (0 : ℝ)..t, work ν M.lower (z M ν x n) (GraphState.raw ν x) r := by
  have H : AbsolutelyContinuousOnInterval (fun r => ‖v M ν x n r‖^2) 0 t :=
    (energy_ac M ν x n).mono
    (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le (length_pos h).le).symm ▸ ht))
  rw [← v_zero M ν x n, add_comm, ← sub_eq_iff_eq_add, ← H.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [energy_deriv M ν x n] with r hd hr
  exact (hd (Icc_subset_Icc_right ht.2 ((uIcc_of_le ht.1) ▸ uIoc_subset_uIcc hr))).deriv

def q (t : ℝ) := Real.exp (-(2 * ν.val) * t)

theorem q_pos (t : ℝ) : 0 < q ν t := Real.exp_pos _

private theorem q_anti {s t : ℝ} (hst : s ≤ t) : q ν t ≤ q ν s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst
    (neg_nonpos.mpr (mul_nonneg (by norm_num) ν.property.le)))

private theorem weighted_deriv (n : ℕ) :
    ∀ᵐ r, r ∈ Icc 0 (slabLength h) →
      deriv (fun s => q ν s * ‖v M ν x n s‖ ^ 2) r +
        (q ν (slabLength h) * ν.val) * ‖z M ν x n r‖^2 ≤
        ‖GraphState.raw ν x r‖^2 / ν.val := by
  filter_upwards [energy_deriv M ν x n] with r hd hr
  have dm : HasDerivAt (q ν) (q ν r * (-(2 * ν.val))) r := by
    unfold q
    exact (hasDerivAt_const_mul (x := r) (-(2 * ν.val))).exp
  have dp : HasDerivAt (fun s => q ν s * ‖v M ν x n s‖ ^ 2)
      (q ν r * (-(2 * ν.val)) * ‖v M ν x n r‖ ^ 2 +
        q ν r * work ν M.lower (z M ν x n) (GraphState.raw ν x) r) r :=
    dm.mul (hd hr)
  rw [dp.deriv]
  have H := trace_bound ν (z M ν x n r) (GraphState.raw ν x r) (‖v M ν x n r‖^2)
    (work ν M.lower (z M ν x n) (GraphState.raw ν x) r) (by
      rw [work,Jz M ν x n hr,sub_add_cancel])
  have hq : q ν r ≤ 1 := (q_anti ν hr.1).trans_eq (by simp [q])
  have h₁ := mul_le_mul_of_nonneg_left H (q_pos ν r).le
  have h₂ := mul_le_mul_of_nonneg_right (q_anti ν hr.2)
    (mul_nonneg ν.property.le (sq_nonneg ‖z M ν x n r‖))
  have h₃ := mul_le_of_le_one_left
    (div_nonneg (sq_nonneg ‖GraphState.raw ν x r‖) ν.property.le) hq
  linarith only [h₁,h₂,h₃]

/-- The factor on both left terms may be lowered to the value at the
right endpoint of the slab. This keeps both estimates independent of n. -/
theorem budget (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    q ν (slabLength h) * ‖v M ν x n t‖^2 +
      (q ν (slabLength h) * ν.val) * (∫ r in (0 : ℝ)..t, ‖z M ν x n r‖^2) ≤ ‖x‖^2 := by
  let c := q ν (slabLength h) * ν.val
  let a := fun s => q ν s * ‖v M ν x n s‖^2
  let F := fun r => ‖GraphState.raw ν x r‖^2 / ν.val
  have hs : uIcc 0 t ⊆ uIcc 0 (slabLength h) :=
    uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le (length_pos h).le).symm ▸ ht)
  have hc : ContDiff ℝ 1 (q ν) := by unfold q; fun_prop
  have ha : AbsolutelyContinuousOnInterval a 0 t :=
    hc.contDiffOn.absolutelyContinuousOnInterval.mul ((energy_ac M ν x n).mono hs)
  have hz : IntervalIntegrable (fun r => ‖z M ν x n r‖^2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((z_mem M ν x n).integrable_norm_pow (p:=2) (by decide)).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
  have hf : IntervalIntegrable F volume 0 (slabLength h) := GraphState.raw_integrable ν x
  have hft : IntegrableOn F (Ioc 0 t) volume :=
    hf.1.mono_set (Ioc_subset_Ioc_right ht.2)
  have hi : a t - a 0 + c * (∫ r in (0 : ℝ)..t, ‖z M ν x n r‖^2) ≤ ∫ r in 0..t, F r := by
    rw [← ha.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ha.intervalIntegrable_deriv (hz.const_mul c),
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_mono_ae (ha.intervalIntegrable_deriv.add (hz.const_mul c)).1 hft
    filter_upwards [ae_restrict_of_ae (weighted_deriv M ν x n),
      ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with r hdr hr
    exact hdr ⟨hr.1.le,hr.2.trans ht.2⟩
  have hm : (∫ r in (0 : ℝ)..t, F r) ≤ ∫ r in 0..slabLength h, F r := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le (length_pos h).le]
    apply setIntegral_mono_set hf.1
    · exact .of_forall fun _ => div_nonneg (sq_nonneg _) ν.property.le
    · exact .of_forall fun _ h' => Ioc_subset_Ioc_right ht.2 h'
  have h0 : a 0 ≤ ‖x.fst‖^2 := by
    dsimp only [a]
    rw [v_zero,show q ν 0 = 1 by simp [q],one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (contraction M n x.fst) 2
  have he : q ν (slabLength h) * ‖v M ν x n t‖^2 ≤ a t :=
    mul_le_mul_of_nonneg_right (q_anti ν ht.2) (sq_nonneg _)
  rw [GraphState.state_norm ν x]
  change _ + c * _ ≤ ‖x.fst‖^2 + ∫ r in 0..slabLength h, F r
  linarith only [hi,hm,he,h0]

theorem v_bound (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (slabLength h)) :
    ‖v M ν x n t‖^2 ≤ ‖x‖^2 / q ν (slabLength h) := by
  rw [le_div_iff₀ (q_pos ν _),mul_comm]
  exact (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (q_pos ν _).le ν.property.le)
      (intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => sq_nonneg _)))).trans
        (budget M ν x n ht)

theorem Z_bound (n : ℕ) :
    ‖Z M ν x n‖^2 ≤ ‖x‖^2 / (q ν (slabLength h) * ν.val) := by
  rw [Z_sq,le_div_iff₀ (mul_pos (q_pos ν _) ν.property),mul_comm]
  exact (le_add_of_nonneg_left (mul_nonneg (q_pos ν _).le (sq_nonneg _))).trans
    (budget M ν x n (right_mem_Icc.mpr (length_pos h).le))

end Band
end MMSMPhysical.LocalNative.Deterministic
end
