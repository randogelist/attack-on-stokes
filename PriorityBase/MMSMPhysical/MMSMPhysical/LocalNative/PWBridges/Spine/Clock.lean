import MMSMPhysical.LocalNative.Deterministic.main

/-!
BX03. Differentiate the projected graph equation at every interior time.
The backward evolution below acts only on a bounded frequency band.
-/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore CXCore.HeatKernel Deterministic Deterministic.Band
namespace Clock

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A primitive on the line. The derivative is specified only on the closed slab. -/
theorem primitive_on {s T : ℝ} (hst : s ≤ T) {g : ℝ → Y}
    (cg : ContinuousOn g (Icc s T)) :
    ∃ F : ℝ → Y, F s = 0 ∧ Continuous F ∧ ∀ t ∈ Icc s T, HasDerivAt F (g t) t := by
  let k := fun r : ℝ => max s (min r T)
  let v := fun r => g (k r)
  have hm (r : ℝ) : k r ∈ Icc s T :=
    ⟨le_max_left _ _, max_le hst (min_le_right _ _)⟩
  have cv : Continuous v :=
    cg.comp_continuous (show Continuous k by unfold k; fun_prop) hm
  let F := fun t => ∫ r in s..t, v r
  have hd (t : ℝ) : HasDerivAt F (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable s t)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  refine ⟨F, by simp [F], continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt), ?_⟩
  intro t ht
  exact (hd t).congr_deriv (by simp only [v,k,min_eq_left ht.2,max_eq_right ht.1])

open NormedSpace

private theorem forward (A : Y →L[ℝ] Y) (r : ℝ) :
    HasDerivAt (propagator A) (A * propagator A r) r :=
  hasDerivAt_exp_smul_const' A r

private theorem diff (A : Y →L[ℝ] Y) (t r : ℝ) (x : Y) :
    propagator A t (propagator (-A) r x) = propagator A (t-r) x := by
  have hc : Commute (t • A) ((-r) • A) := by
    change (t • A) * ((-r) • A) = ((-r) • A) * (t • A)
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]
  have he := exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
    ((expSeries_radius_eq_top ℝ (Y →L[ℝ] Y)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (Y →L[ℝ] Y)).symm ▸ edist_lt_top _ _)
  change (exp (t • A) * exp (r • -A)) x = exp ((t-r) • A) x
  rw [smul_neg, ← neg_smul, ← he, ← add_smul, sub_eq_add_neg]

private theorem backwards (A : Y →L[ℝ] Y) (t r : ℝ) (x : Y) :
    propagator (-A) t (propagator A r x) = propagator (-A) (t-r) x := by
  simpa only [neg_neg] using diff (-A) t r x

private theorem cancel (A : Y →L[ℝ] Y) (t : ℝ) (x : Y) :
    propagator A t (propagator (-A) t x) = x := by
  rw [diff, sub_self]
  simp [propagator]

/-- Differentiate after undoing the integrating factor on a neighborhood. -/
private theorem derivative (A : Y →L[ℝ] Y) (x : Y) {s T : ℝ} {F u g : ℝ → Y}
    (hd : ∀ t ∈ Icc s T, HasDerivAt F (propagator (-A) t (g t)) t)
    (hu : ∀ t ∈ Icc s T, propagator (-A) t (u t) = x + F t)
    {t : ℝ} (ht : t ∈ Ioo s T) :
    HasDerivAt u (A (u t) + g t) t := by
  have eq (r : ℝ) (hr : r ∈ Icc s T) : u r = propagator A r (x + F r) := by
    rw [← hu r hr, cancel]
  have ht' : t ∈ Icc s T := ⟨ht.1.le,ht.2.le⟩
  have h := (forward A t).clm_apply ((hd t ht').const_add x)
  have hh : HasDerivAt (fun r => propagator A r (x + F r)) (A (u t) + g t) t := by
    apply h.congr_deriv
    change A (propagator A t (x + F t)) + propagator A t (propagator (-A) t (g t)) = _
    rw [cancel, ← eq t ht']
  exact hh.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun r hr => eq r hr))

private theorem integrate (K : Y →L[ℝ] Y) (g v : ℝ → Y) (x y : Y)
    (hi : IntervalIntegrable g volume 0 1) (hc : ContinuousOn v (Icc 0 1))
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt v (K (g q)) q)
    (he : v 1 = 0) (hs : v 0 = -y) :
    K (x + ∫ q in (0 : ℝ)..1, g q) = K x + y := by
  have hj : IntervalIntegrable (fun q => K (g q)) volume 0 1 :=
    ⟨K.integrable_comp hi.1, K.integrable_comp hi.2⟩
  have h : (∫ q in (0 : ℝ)..1, K (g q)) = v 1 - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun q => K (g q))
      zero_le_one hc hd hj
  rw [map_add, ← K.intervalIntegral_comp_comm hi, h, he, hs, zero_sub, neg_neg]

end

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω} {P : ProductFacts M} {ν : MMSM.RealViscosity}
variable {s δ : ℝ} {z : ℝ → M.X}

private theorem normalize (b τ a : ℝ) (hb : 0 < b) :
    b⁻¹ * (Real.sqrt (b⁻¹) * (-τ * fourthRoot ((b ^ 2) ^ 3) * a)) = -τ * a := by
  have hr : fourthRoot ((b^2)^3) = b * Real.sqrt b := by
    rw [fourthRoot, show (b^2)^3 = (b^3)^2 by ring, Real.sqrt_sq (by positivity),
      show b^3 = b^2*b by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
  have h := Real.sqrt_pos.mpr hb
  rw [hr, Real.sqrt_inv]
  field_simp

private theorem mixed_lower (P : ProductFacts M) (ν : MMSM.RealViscosity)
    (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) (hle : τ ≤ δ) (x : M.X) :
    M.lower (M.half ((mixedKernel P ν δ).P τ (theta M x) x)) =
      (-τ) • M.S ν τ (graphFlux P x x) := by
  let a : M.X := (mixedKernel P ν δ).P τ (theta M x) x
  let b := graphFlux P x x
  have hp := mixed_ae P ν δ τ hτ hle (theta M x) x
  rw [mixed_theta P (by omega)] at hp
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.lower_ae (M.half a), M.half_ae a, hp,
    Lp.coeFn_smul (-τ) (M.S ν τ b).val, M.S_ae ν τ b] with k hl hh h hs he
  change (M.lower (M.half a)).val k = ((-τ) • (M.S ν τ b).val : M.Full) k
  rw [hl, hh, hs, Pi.smul_apply, he, max_eq_left hτ]
  dsimp only [a,b]
  rw [h]
  simp only [smul_smul, decay]
  rw [normalize _ _ _ (M.bessel_pos k)]

private def blockMap (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ) (t : ℝ) :
    M.X →L[ℝ] M.X :=
  (propagator (-(L M ν n)) t).comp ((B M n).comp (M.lower.comp M.half))

private theorem free (n : ℕ) (a : M.X) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    blockMap M ν n (s+τ) (M.S ν τ (M.half a)) =
      propagator (-(L M ν n)) s (B M n (twice M a)) := by
  have e : M.lower (M.half (M.S ν τ (M.half a))) = M.S ν τ (twice M a) := by
    change M.lower (M.act M.halfSym (M.act (M.freeSymbol ν τ) (M.half a))) = _
    rw [commute M M.halfSym (M.freeSymbol ν τ), lower_comm]
    rfl
  change propagator (-(L M ν n)) (s+τ)
    (B M n (M.lower (M.half (M.S ν τ (M.half a))))) = _
  rw [e, ← on_band M ν hτ, backwards, add_sub_cancel_right]

private theorem reverse_block (hd : 2 ≤ d) (hδ : 0 < δ)
    (y : Paths M) (hy : ∀ t, M.half (z t) = y (clock s δ t)) (n : ℕ)
    (F : ℝ → M.X) (dF : ∀ r ∈ Icc s (s+δ), HasDerivAt F
      (propagator (-(L M ν n)) r (B M n (forcing P z r))) r)
    (t : UnitTime) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun w => -F (back s δ t w))
      (blockMap M ν n (s+δ*t.val)
        ((mixedKernel P ν δ).integrand δ (thetaPath M y) y t q)) q := by
  let r := back s δ t q
  let τ := δ*t.val*q^4
  have hτ : 0 ≤ τ := mul_nonneg (mul_nonneg hδ.le t.property.1) (by positivity)
  have hle : τ ≤ δ :=
    (mul_le_of_le_one_right (mul_nonneg hδ.le t.property.1) (pow_le_one₀ hq.1.le hq.2.le)).trans
      (mul_le_of_le_one_right hδ.le t.property.2)
  have hr : r ∈ Icc s (s+δ) := by
    have m := back_range (s := s) (t := t) hδ (show q ∈ Icc (0 : ℝ) 1 from ⟨hq.1.le,hq.2.le⟩)
    exact ⟨m.1, m.2.trans (add_le_add le_rfl (mul_le_of_le_one_right hδ.le t.property.2))⟩
  have hi : y (earlier t q) = M.half (z r) := by
    rw [hy]
    unfold r
    rw [back_eq ⟨hq.1.le,hq.2.le⟩, clock_eval s hδ]
  have er : s+δ*t.val-τ = r := by unfold r τ back; ring
  apply (((dF r hr).scomp q (back_deriv s δ t hq.1)).neg).congr_deriv
  change -(((4/q) * (-τ)) • propagator (-(L M ν n)) r (B M n (forcing P z r))) =
    propagator (-(L M ν n)) (s+δ*t.val) (B M n (M.lower (M.half
      ((4/q : ℝ) • (mixedKernel P ν δ).P τ (theta M (y (earlier t q))) (y (earlier t q))))))
  rw [hi, M.half.map_smul, M.lower.map_smul, mixed_lower P ν hd hτ hle]
  simp only [map_smul]
  rw [← on_band M ν hτ, backwards, er, forcing,
    map_neg, map_neg, smul_neg, neg_neg, smul_smul]

private theorem conjugated (hd : 2 ≤ d) (hδ : 0 < δ) (a : M.X)
    (y : Paths M) (eq : y = heatPath M ν δ (M.half a) + graphQ P ν δ y y)
    (hy : ∀ t, M.half (z t) = y (clock s δ t)) (n : ℕ)
    (F : ℝ → M.X) (F₀ : F s = 0) (cF : Continuous F)
    (dF : ∀ r ∈ Icc s (s+δ), HasDerivAt F
      (propagator (-(L M ν n)) r (B M n (forcing P z r))) r)
    (t : UnitTime) :
    propagator (-(L M ν n)) (s+δ*t.val) (B M n (twice M (z (s+δ*t.val)))) =
      propagator (-(L M ν n)) s (B M n (twice M a)) + F (s+δ*t.val) := by
  let H := mixedKernel P ν δ
  let K := blockMap M ν n (s+δ*t.val)
  have ey : y t = M.S ν (δ*t.val) (M.half a) +
      intervalIntegral (E := M.X) (H.integrand δ (thetaPath M y) y t) 0 1 volume := by
    have h := congrArg (fun w : Paths M => w t) eq
    change y t = M.S ν (δ*t.val) (M.half a) + graphQ P ν δ y y t at h
    have hQ : graphQ P ν δ y y t =
        intervalIntegral (E := M.X) (H.integrand δ (thetaPath M y) y t) 0 1 volume :=
      H.Q_apply hδ (thetaPath M y) y t
    exact h.trans (congrArg (fun v : M.X => M.S ν (δ*t.val) (M.half a) + v) hQ)
  have hz : M.half (z (s+δ*t.val)) = y t := by rw [hy, clock_eval s hδ]
  have hb : Continuous (back s δ t) := by unfold back; fun_prop
  have h := integrate K (H.integrand δ (thetaPath M y) y t) (fun q => -F (back s δ t q))
    (M.S ν (δ*t.val) (M.half a)) (F (s+δ*t.val))
    (H.integrable hδ (thetaPath M y) y t) (cF.comp hb).neg.continuousOn
    (fun q hq => reverse_block hd hδ y hy n F dF t hq)
    (by simp [back,F₀]) (by simp [back])
  change K (M.half (z (s+δ*t.val))) = _
  rw [hz, ey, h]
  exact congrArg (· + F (s+δ*t.val)) (free (ν := ν) n a (mul_nonneg hδ.le t.property.1) s)

theorem projected (hd : 2 ≤ d) (hδ : 0 < δ) (a : M.X)
    (y : Paths M) (eq : y = heatPath M ν δ (M.half a) + graphQ P ν δ y y)
    (hy : ∀ t, M.half (z t) = y (clock s δ t))
    (cz : ContinuousOn z (Icc s (s+δ))) (n : ℕ) (t : ℝ) (ht : t ∈ Ioo s (s+δ)) :
    HasDerivAt (fun r => B M n (twice M (z r))) (B M n (timeRHS P ν (z t))) t := by
  let A := L M ν n
  let g := fun r => B M n (forcing P z r)
  have cg : ContinuousOn g (Icc s (s+δ)) :=
    (B M n).continuous.comp_continuousOn (forcing_cont cz)
  have ca : Continuous (propagator (-A)) :=
    (show Differentiable ℝ (propagator (-A)) from fun r =>
      (forward (-A) r).differentiableAt).continuous
  have cv : ContinuousOn (fun r => propagator (-A) r (g r)) (Icc s (s+δ)) :=
    ca.continuousOn.clm_apply cg
  obtain ⟨F,F₀,cF,dF⟩ := primitive_on (le_add_of_nonneg_right hδ.le) cv
  have he (r : ℝ) (hr : r ∈ Icc s (s+δ)) :
      propagator (-A) r (B M n (twice M (z r))) =
        propagator (-A) s (B M n (twice M a)) + F r := by
    have hh := conjugated hd hδ a y eq hy n F F₀ cF dF (clock s δ r)
    have htime : s+δ*(clock s δ r).val = r := by
      rw [clock_val hδ hr]
      field_simp [hδ.ne']
      ring
    rw [htime] at hh
    exact hh
  apply (derivative A (propagator (-A) s (B M n (twice M a)))
    (u := fun r => B M n (twice M (z r))) (g := g) dF he ht).congr_deriv
  change L M ν n (B M n (twice M (z t))) + B M n (forcing P z t) = _
  simp only [band_generator, timeRHS, forcing, sub_eq_add_neg, map_add, map_neg]

end Clock
end MMSMPhysical.LocalNative.PWBridges
end
