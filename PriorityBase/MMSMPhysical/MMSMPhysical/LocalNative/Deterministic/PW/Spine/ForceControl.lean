import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Recovery
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Orbit
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.RateBound

/-!
W04 and W05 on the native angular chart. W04 follows from the window
bounds without continuity. For W05 every fixed band of every order
depends continuously on the physical L² class. The next order controls
its complement uniformly on each compact prefix.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open Competitors Band CXCore Recovery
variable {d : ℕ}
variable {H R : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}

namespace ForceControl

theorem uniform_order (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hR : R ∈ Ioo (0 : ℝ) H) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R,
      ‖(angular d).higher m ((wholeModel d hd).high (u t))‖ ≤ C := by
  exact Competitors.prefix_order (ν := ν) hd sol hR
    (z := fun t => (wholeModel d hd).high (u t))
    (fun t ht => snapshot hd (hR.1.trans hR.2) sol (t := t) ⟨ht.1,ht.2.trans_lt hR.2⟩) m

private theorem tail {x : (angular d).X} (hx : x ∈ (angular d).smoothCore) (m : ℕ)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    dist ((angular d).higher m x) (E (angular d) n ((angular d).higher m x)) ≤
      (n : ℝ)⁻¹ * ‖(angular d).higher (m+1) x‖ := by
  let y := (angular d).higher m x
  have h : ∀ᵐ k ∂(angular d).μ,
      ((angular d).higher (m+1) x).val k = (angular d).bessel k • y.val k := by
    filter_upwards [higher_spec (angular d) hx (m+1),higher_spec (angular d) hx m] with k hk hh
    unfold y
    rw [hk,hh,Chart.higherRaw,Chart.higherRaw,pow_succ',smul_smul]
  rw [dist_eq_norm]
  apply (angular d).scale_bound _ _ (inv_nonneg.mpr hn.le)
  filter_upwards [e_ae (angular d) n y, h, Lp.coeFn_sub y.val (E (angular d) n y).val]
    with k he hh hs
  change ‖(y.val - (E (angular d) n y).val) k‖ ≤ _
  rw [hs, Pi.sub_apply, he, hh]
  by_cases hk : (angular d).bessel k ≤ n
  · simp only [cut, if_pos hk, one_smul, sub_self, norm_zero]
    positivity
  · simp only [cut, if_neg hk, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg ((angular d).bessel_pos k).le]
    rw [le_inv_mul_iff₀ hn]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hk) (norm_nonneg _)

private theorem next_band {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (m n : ℕ) : E (angular d) n ((angular d).higher (m+1) x) =
      B (angular d) n (E (angular d) n ((angular d).higher m x)) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [e_ae (angular d) n ((angular d).higher (m+1) x),
    b_ae (angular d) n (E (angular d) n ((angular d).higher m x)),
    e_ae (angular d) n ((angular d).higher m x),
    higher_spec (angular d) hx (m+1), higher_spec (angular d) hx m] with k h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]
  by_cases hk : (angular d).bessel k ≤ n <;>
    simp [cut,Band.weight,hk,Chart.higherRaw,pow_succ',smul_smul]

/-- Every angular Sobolev coordinate is continuous on a compact prefix. -/
theorem high_continuous (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hR : R ∈ Ioo (0 : ℝ) H) (hc : ContinuousOn (classOn H u) (Ico 0 H)) (m : ℕ) :
    ContinuousOn (fun t => (angular d).higher m ((wholeModel d hd).high (u t))) (Icc 0 R) := by
  let z := fun t => (wholeModel d hd).high (u t)
  have incl : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ h => ⟨h.1,h.2.trans_lt hR.2⟩
  have hH := hR.1.trans hR.2
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : z t ∈ (angular d).smoothCore ∧
      wholeVelocity (z t) = u t := snapshot hd hH sol (incl ht)
  have c (n j : ℕ) : ContinuousOn
      (fun r => E (angular d) n ((angular d).higher j (z r))) (Icc 0 R) := by
    induction j with
    | zero =>
      simp only [Chart.higher_zero]
      apply ((angular d).lower.continuous.comp_continuousOn
        ((bandMap d n).continuous.comp_continuousOn (hc.mono incl))).congr
      intro r hr
      change E (angular d) n (z r) = (angular d).lower (bandMap d n (classOn H u r))
      rw [band_velocity hd hH sol (incl hr) n,JB]
    | succ j ih =>
      apply ((B (angular d) n).continuous.comp_continuousOn ih).congr
      exact fun r hr => next_band (hz r hr).1 j n
  obtain ⟨C,hC,hb⟩ := uniform_order hd ν sol hR (m+1)
  let y := fun r => (angular d).higher m (z r)
  change ContinuousOn y (Icc 0 R)
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε/3))
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let v := fun r => E (angular d) n (y r)
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : dist (y r) (v r) < ε/3 := by
    apply lt_of_le_of_lt (tail (hz r hr).1 m hp)
    rw [inv_mul_lt_iff₀ hp]
    exact (hb r hr).trans_lt ((div_lt_iff₀ hε').mp hn)
  have cv : ContinuousOn v (Icc 0 R) := c n m
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (cv t ht) _ hε'] with r hr hrt
  have hlast : dist (v t) (y t) < ε/3 := by rw [dist_comm]; exact he t ht
  linarith [dist_triangle (y r) (v r) (y t), dist_triangle (v r) (v t) (y t), he r hr]

/-- Physical Plancherel holds for every L² class, including a difference
of two forces. There is no inverse on the closed chart in this step. -/
theorem full_norm (v : PhysicalL2 d) : ‖fullTransform d v‖ = ‖v‖ := by
  have hv : Euclidean.FiniteSlice (v : Euclidean.Field d) :=
    fun i => (Lp.memLp v).continuousLinearMap_comp (SchwartzEntry.component i)
  have he := fullTransform_ae hv (w := v) (Filter.EventuallyEq.rfl)
  have h₁ : ‖v‖ ^ 2 = ∫ k, ‖v k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)
  have h₂ : ENNReal.ofReal (‖v‖ ^ 2) = Euclidean.fieldMoment 0 v := by
    rw [AngularMoment.fieldMoment_zero_eq_energy _ hv,h₁]
    exact ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)
  have h₃ : ENNReal.ofReal (‖fullTransform d v‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [h₂,AngularMoment.formula _ hv 0,(angular d).norm_sq]
    rw [ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp (fullTransform d v)).integrable_norm_pow (p := 2) (by decide))
      (.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [he] with q hq
    rw [hq,pow_zero,one_mul]
  have hh := congrArg ENNReal.toReal h₃
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hh

theorem force_coeff (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (hH : 0 < H)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) {w : (angular d).X} (hw : w ∈ (angular d).smoothCore)
    (he : twice (angular d) w = timeRHS (WP d hd) ν ((wholeModel d hd).high (u t))) :
    fullTransform d (forceClass ν.val H u t) =ᵐ[(angular d).μ] coefficients (angular d) w := by
  have hf := force_representation hd ν hH sol ht hw he
  obtain ⟨hv,_,_,_,hc⟩ := wholeTransform d hd w hw
  exact (fullTransform_ae hv hf).trans (AngularMoment.recover hd w hv hc)

theorem bounded (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hR : R ∈ Ioo (0 : ℝ) H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R, ‖forceClass ν.val H u t‖ ≤ C := by
  let z := fun t => (wholeModel d hd).high (u t)
  have incl : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ h => ⟨h.1,h.2.trans_lt hR.2⟩
  have hH := hR.1.trans hR.2
  have hz : ∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore :=
    fun _ ht => (snapshot hd hH sol (incl ht)).1
  obtain ⟨w, hw, hw', _⟩ := spatialRate (WP d hd) ν hd (Translation.whole_wave d) hz
  have he : ∀ t ∈ Icc (0 : ℝ) R, twice (angular d) (w t) = timeRHS (WP d hd) ν (z t) :=
    fun t ht => band_ext (hw' t ht)
  obtain ⟨C,hC,hb⟩ := rateBound (WP d hd) ν hd (Translation.whole_wave d)
    hz (uniform_order hd ν sol hR) he
  refine ⟨C,hC,?_⟩
  intro t ht
  refine le_trans ?_ (hb t ht)
  rw [← full_norm]
  change ‖fullTransform d (forceClass ν.val H u t)‖ ≤ ‖(w t).val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [force_coeff hd ν hH sol (incl ht) (hw t ht) (he t ht)] with k hk
  rw [hk]
  exact AngularMoment.coeff_le _ _

theorem continuous_force (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (sol : Euclidean.Evolution ν.val a u p (ENNReal.ofReal H))
    (hc : ContinuousOn (classOn H u) (Ico 0 H)) :
    ContinuousOn (forceClass ν.val H u) (Ico 0 H) := by
  intro t ht
  obtain ⟨R,htR,hRH⟩ := exists_between ht.2
  have hR : R ∈ Ioo (0 : ℝ) H := ⟨ht.1.trans_lt htR,hRH⟩
  let z := fun r => (wholeModel d hd).high (u r)
  have incl : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ hr => ⟨hr.1,hr.2.trans_lt hRH⟩
  have hH := ht.1.trans_lt ht.2
  have hz : ∀ r ∈ Icc (0 : ℝ) R, z r ∈ (angular d).smoothCore :=
    fun _ hr => (snapshot hd hH sol (incl hr)).1
  obtain ⟨w,hw,he,hb⟩ := spatialRate (WP d hd) ν hd (Translation.whole_wave d) hz
  have hj : ∀ m : ℕ, ContDiffOn ℝ (↑(0 : ℕ) : ℕ∞ω)
      (fun r => (angular d).higher m (z r)) (Icc 0 R) := by
    intro m
    simpa only [Nat.cast_zero, contDiffOn_zero] using high_continuous hd ν sol hR hc m
  have cw : ContinuousOn w (Icc 0 R) := by
    simpa only [Chart.higher_zero] using (hb 0 hj 0).continuousOn
  let F := forceClass ν.val H u
  have hf (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) :
      fullTransform d (F r) =ᵐ[(angular d).μ] coefficients (angular d) (w r) :=
    force_coeff hd ν hH sol (incl hr) (hw r hr) (band_ext (he r hr))
  have ht' : t ∈ Icc (0 : ℝ) R := ⟨ht.1,htR.le⟩
  have hft : ContinuousWithinAt F (Icc (0 : ℝ) R) t := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (cw t ht') ε hε] with r hr hrt
    apply lt_of_le_of_lt _ hrt
    change dist (F r) (F t) ≤ dist (w r) (w t)
    rw [dist_eq_norm,dist_eq_norm,← full_norm,map_sub]
    change ‖fullTransform d (F r) - fullTransform d (F t)‖ ≤ ‖(w r).val - (w t).val‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (fullTransform d (F r)) (fullTransform d (F t)),
      hf r hr,hf t ht',Lp.coeFn_sub (w r).val (w t).val] with k hl h₁ h₂ hk
    have hq := AngularMoment.coeff_le (w r - w t) k
    change ‖(Real.sqrt ((angular d).bessel k ^ d))⁻¹ • ((w r).val - (w t).val) k‖ ≤
      ‖((w r).val - (w t).val) k‖ at hq
    rw [hl,Pi.sub_apply,h₁,h₂,coefficients,coefficients,← smul_sub]
    rw [hk,Pi.sub_apply] at hq ⊢
    exact hq
  apply hft.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
    with r hr hlt
  exact ⟨hr.1,le_of_lt hlt⟩

end ForceControl
end MMSMPhysical.LocalNative.Deterministic.PW
end
