import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TimeRate

/-!
P08 and P16. Use a single integrating factor on each bounded band.
The forcing extends continuously to all times by the supplied clock
identity. Evaluate its primitive on the reversed quartic clock, then
differentiate the resulting equality on the open physical interval.
-/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore CXCore.HeatKernel Band
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

namespace Projection

section Factors
open NormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable (A : V →L[ℝ] V) (s : ℝ) (a : V) {g : ℝ → V}

/-- Same exponential calculation as in Band.band_ode, with physical rather
than elapsed time as the integration variable. -/
private theorem prop_diff (t r : ℝ) (x : V) :
    propagator A t (propagator (-A) r x) = propagator A (t-r) x := by
  have hc : Commute (t • A) ((-r) • A) := by
    change (t • A) * ((-r) • A) = ((-r) • A) * (t • A)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]
  have he := exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((expSeries_radius_eq_top ℝ (V →L[ℝ] V)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (V →L[ℝ] V)).symm ▸ edist_lt_top _ _)
  change (exp (t • A) * exp (r • -A)) x = exp ((t-r) • A) x
  rw [smul_neg, ← neg_smul, ← he, ← add_smul, sub_eq_add_neg]

def primitive (g : ℝ → V) (t : ℝ) :=
  propagator (-A) s a + ∫ r in s..t, propagator (-A) r (g r)

def flow (g : ℝ → V) (t : ℝ) := propagator A t (primitive A s a g t)

theorem primitive_deriv (hg : Continuous g) (r : ℝ) :
    HasDerivAt (primitive A s a g) (propagator (-A) r (g r)) r := by
  have hp : Continuous (propagator (-A)) :=
    (show Differentiable ℝ (propagator (-A)) from fun t =>
      (hasDerivAt_exp_smul_const (-A) t).differentiableAt).continuous
  have h : Continuous (fun t => propagator (-A) t (g t)) := hp.clm_apply hg
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable s r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add
      (propagator (-A) s a)

theorem flow_deriv (hg : Continuous g) (r : ℝ) :
    HasDerivAt (flow A s a g) (A (flow A s a g r) + g r) r := by
  have hp : HasDerivAt (propagator A) (A * propagator A r) r :=
    hasDerivAt_exp_smul_const' A r
  apply (hp.clm_apply (primitive_deriv A s a hg r)).congr_deriv
  change A (flow A s a g r) + propagator A r (propagator (-A) r (g r)) = _
  rw [prop_diff, sub_self]
  simp [propagator]

theorem back_primitive (hg : Continuous g) (δ : ℝ) (t : UnitTime)
    {q : ℝ} (hq : 0 < q) :
    HasDerivAt
      (fun r => -propagator A (s+δ*t.val) (primitive A s a g (back s δ t r)))
      (-(((4/q) * (-(δ*t.val*q^4))) •
        propagator A (δ*t.val*q^4) (g (back s δ t q)))) q := by
  let T := s+δ*t.val
  let r := back s δ t q
  have h : HasDerivAt (fun u => propagator A T (primitive A s a g u))
      (propagator A T (propagator (-A) r (g r))) r :=
    (propagator A T).hasFDerivAt.comp_hasDerivAt r (primitive_deriv A s a hg r)
  apply ((h.scomp q (back_deriv s δ t hq)).neg).congr_deriv
  rw [prop_diff, show T-r = δ*t.val*q^4 by unfold T r back; ring]

private theorem integrate_back (K : V →L[ℝ] V) (w v : ℝ → V) (b c : V)
    (hi : IntervalIntegrable w volume 0 1) (hc : ContinuousOn v (Icc 0 1))
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt v (K (w q)) q)
    (h₁ : v 1 = -(K b)) (h₀ : v 0 = -c) :
    K (b + ∫ q in (0 : ℝ)..1, w q) = c := by
  have hj : IntervalIntegrable (fun q => K (w q)) volume 0 1 :=
    ⟨K.integrable_comp hi.1, K.integrable_comp hi.2⟩
  have he : (∫ q in (0 : ℝ)..1, K (w q)) = v 1 - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun q => K (w q))
      zero_le_one hc hd hj
  rw [map_add, ← K.intervalIntegral_comp_comm hi, he, h₁, h₀,
    sub_neg_eq_add, add_neg_cancel_left]

end Factors

variable {ν : MMSM.RealViscosity} {P : ProductFacts M} {s δ : ℝ} {z : ℝ → M.X}

private theorem scale_cancel {b : ℝ} (hb : 0 < b) (t e : ℝ) :
    b⁻¹ * (Real.sqrt (b⁻¹) * (-t * fourthRoot ((b ^ 2) ^ 3) * e)) = -t * e := by
  have hr : fourthRoot ((b^2)^3) = b * Real.sqrt b := by
    rw [fourthRoot, show (b^2)^3 = (b^3)^2 by ring, Real.sqrt_sq (pow_nonneg hb.le 3),
      show b^3 = b^2*b by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  have hs := Real.sqrt_pos.mpr hb
  rw [hr, Real.sqrt_inv]
  field_simp <;> ring

/-- Cancel the three halves of a Bessel order in the mixed kernel.
This includes the zero lag, without any division by the lag. -/
theorem mixed_cancel (P : ProductFacts M) (ν : MMSM.RealViscosity) (hd : 2 ≤ d)
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hl : τ ≤ δ) (x y : M.X) :
    M.lower (M.half ((mixedKernel P ν δ).P τ (theta M x) y)) =
      (-τ) • M.S ν τ (graphFlux P x y) := by
  let u : M.X := (mixedKernel P ν δ).P τ (theta M x) y
  let v := graphFlux P x y
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae (M.half u), M.half_ae u, mixed_ae P ν δ τ hτ hl (theta M x) y,
    Lp.coeFn_smul (-τ) (M.S ν τ v).val, M.S_ae ν τ v] with k h₁ h₂ h₃ h₄ h₅
  change (M.lower (M.half u)).val k = ((-τ) • (M.S ν τ v).val : M.Full) k
  rw [h₁, h₂, h₄, Pi.smul_apply, h₅, max_eq_left hτ]
  dsimp only [u, v]
  rw [h₃, mixed_theta P (by omega), decay]
  simp only [smul_smul]
  exact congrArg (fun c : ℝ => c • (graphFlux P x y).val k)
    (scale_cancel (M.bessel_pos k) τ _)

def K (M : Chart d Ω) (n : ℕ) : M.X →L[ℝ] M.X :=
  (B M n).comp (M.lower.comp M.half)

private theorem free (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ)
    (b : M.X) (r : ℝ) (hr : 0 ≤ r) :
    K M n (M.S ν r (M.half b)) = propagator (L M ν n) r (B M n (twice M b)) := by
  have hh : M.half (M.S ν r (M.half b)) = M.S ν r (M.half (M.half b)) :=
    commute M M.halfSym (M.freeSymbol ν r) _
  change B M n (M.lower (M.half (M.S ν r (M.half b)))) = _
  rw [hh, on_band M ν hr]
  exact congrArg (B M n) (lower_comm M (M.freeSymbol ν r) (M.half (M.half b)))

theorem band_flow (hd : 2 ≤ d) (hδ : 0 < δ)
    {b : M.X} {y : Paths M}
    (hy : y = heatPath M ν δ (M.half b) + graphQ P ν δ y y)
    (hz : ∀ t, M.half (z t) = y (clock s δ t))
    (n : ℕ) (hg : Continuous (fun r => B M n (forcing P z r))) (t : UnitTime) :
    B M n (twice M (z (s+δ*t.val))) =
      flow (L M ν n) s (B M n (twice M b)) (fun r => B M n (forcing P z r)) (s+δ*t.val) := by
  let H := mixedKernel P ν δ
  let A := L M ν n
  let a := B M n (twice M b)
  let g := fun r => B M n (forcing P z r)
  let T := s+δ*t.val
  have hv : y t = M.S ν (δ*t.val) (M.half b) +
      intervalIntegral (E := M.X) (H.integrand δ (thetaPath M y) y t) 0 1 volume := by
    exact (congrArg (fun p : Paths M => p t) hy).trans
      (congrArg (fun w : M.X => M.S ν (δ*t.val) (M.half b) + w)
        (H.Q_apply hδ (thetaPath M y) y t))
  change K M n (M.half (z (s+δ*t.val))) = flow A s a g T
  rw [hz, clock_eval s hδ, hv]
  refine integrate_back (V := M.X) (K M n) (H.integrand δ (thetaPath M y) y t)
    (fun q => -propagator A T (primitive A s a g (back s δ t q)))
    _ _ (H.integrable hδ (thetaPath M y) y t) ?_ ?_ ?_ ?_
  · have hc : Continuous (primitive A s a g) :=
      continuous_iff_continuousAt.mpr fun r => (primitive_deriv A s a hg r).continuousAt
    have hb : Continuous (back s δ t) := by unfold back; fun_prop
    exact ((propagator A T).continuous.comp (hc.comp hb)).neg.continuousOn
  · intro q hq
    let r := back s δ t q
    let τ := δ*t.val*q^4
    have ht := t.property.1
    have hp : 0 ≤ τ := mul_nonneg (mul_nonneg hδ.le ht) (by positivity)
    have hl : τ ≤ δ :=
      (mul_le_of_le_one_right (mul_nonneg hδ.le ht) (pow_le_one₀ hq.1.le hq.2.le)).trans
        (mul_le_of_le_one_right hδ.le t.property.2)
    have he : y (earlier t q) = M.half (z r) := by
      rw [hz, show r = s + δ * (earlier t q).val from back_eq ⟨hq.1.le, hq.2.le⟩,
        clock_eval s hδ]
    apply (back_primitive A s a hg δ t hq.1).congr_deriv
    change -(((4/q) * (-τ)) • propagator (L M ν n) τ (B M n (forcing P z r))) =
      B M n (M.lower (M.half ((4/q : ℝ) • H.P τ (theta M (y (earlier t q))) (y (earlier t q)))))
    dsimp only [H]
    rw [on_band M ν hp, he, map_smul, map_smul, mixed_cancel P ν hd hp hl,
      map_smul, map_smul, smul_smul]
    unfold forcing
    rw [map_neg, map_neg, smul_neg, neg_neg]
  · have h₁ : back s δ t 1 = s := by simp [back]
    have hT : T-s = δ*t.val := by unfold T; ring
    rw [h₁, primitive, intervalIntegral.integral_same, add_zero, prop_diff, hT,
      free M ν n b _ (mul_nonneg hδ.le t.property.1)] <;> rfl
  · have h₀ : back s δ t 0 = T := by simp [back, T]
    rw [h₀] <;> rfl

end Projection

variable {ν : MMSM.RealViscosity} {P : ProductFacts M} {s δ : ℝ} {z : ℝ → M.X}

/-- No smoothness of z is required. The equation for the continuous
path and the global clock identity already determine each band. -/
theorem projected (hd : 2 ≤ d) (hδ : 0 < δ)
    {b : M.X} {y : Paths M}
    (hy : y = heatPath M ν δ (M.half b) + graphQ P ν δ y y)
    (hz : ∀ t, M.half (z t) = y (clock s δ t))
    (n : ℕ) (t : ℝ) (ht : t ∈ Ioo s (s+δ)) :
    HasDerivAt (fun r => B M n (twice M (z r))) (B M n (timeRHS P ν (z t))) t := by
  have hcl : Continuous (clock s δ) :=
    continuous_projIcc.comp (by fun_prop : Continuous (fun r : ℝ => (r-s)/δ))
  have hc : Continuous (fun r => M.half (z r)) := by
    simp_rw [hz]
    exact y.continuous.comp hcl
  have cf : Continuous (forcing P z) :=
    (((graphFlux P).continuous.comp hc).clm_apply hc).neg
  let g := fun r => B M n (forcing P z r)
  let A := L M ν n
  let a := B M n (twice M b)
  have hg : Continuous g := (B M n).continuous.comp cf
  have hi (r : ℝ) (hr : r ∈ Icc s (s+δ)) :
      B M n (twice M (z r)) = Projection.flow A s a g r := by
    have he : s + δ * (clock s δ r).val = r := by
      rw [clock_val hδ hr]
      field_simp <;> ring
    have e := Projection.band_flow hd hδ hy hz n hg (clock s δ r)
    rw [he] at e
    exact e
  have hm : Icc s (s+δ) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have eq : A (Projection.flow A s a g t) + g t = B M n (timeRHS P ν (z t)) := by
    rw [← hi t ⟨ht.1.le, ht.2.le⟩]
    dsimp only [A, g, forcing, timeRHS]
    rw [band_generator, ← map_add, sub_eq_add_neg _ (graphFlux P _ _)]
  exact ((Projection.flow_deriv A s a hg t).congr_deriv eq).congr_of_eventuallyEq
    (Filter.eventually_of_mem hm (fun r hr => hi r hr))

theorem timeTests (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) (hw : Translation.AdditiveWave M) : TimeTests P ν := by
  intro s δ _ hδ b _ y hy z hz hc _
  exact {
    rate := spatialRate P ν hd hw hc
    projected := projected hd hδ hy hz
  }

end MMSMPhysical.LocalNative.Deterministic.PW
end
