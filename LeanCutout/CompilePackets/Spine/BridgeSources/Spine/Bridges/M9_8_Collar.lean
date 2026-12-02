import Spine.Bridges.M9_8
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Necessary collar cancellation for a finite-energy singular Euclidean lift. -/

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

private def D (i : Fin (k+1)) (f : Y k → ℝ) (x : Y k) := fderiv ℝ f x (coordinateVector i)

private theorem D_smooth {f : Y k → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin (k+1)) : ContDiff ℝ ∞ (D i f) :=
  spatial_partial_contDiff hf i

private theorem D_compact {f : Y k → ℝ} (hf : HasCompactSupport f) (i : Fin (k+1)) : HasCompactSupport (D i f) :=
  hf.fderiv_apply (𝕜 := ℝ) _

private theorem ibp {f g : Y k → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (i : Fin (k+1)) :
    ∫ x, f x * D i g x = -∫ x, D i f x * g x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((D_smooth hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact (hf.continuous.mul (D_smooth hg i).continuous).integrable_of_hasCompactSupport (D_compact hs i).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

private theorem lap_dual {f g : Y k → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) : ∫ x, f x*lap g x = ∫ x, lap f x*g x := by
  have int1 (i : Fin (k+1)) : Integrable (fun x => f x * D i (D i g) x) :=
    (hf.continuous.mul (D_smooth (D_smooth hg i) i).continuous).integrable_of_hasCompactSupport
      (D_compact (D_compact hs i) i).mul_left
  have int2 (i : Fin (k+1)) : Integrable (fun x => D i (D i f) x * g x) :=
    ((D_smooth (D_smooth hf i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  change (∫ x, f x*(∑ i, D i (D i g) x)) = ∫ x, (∑ i, D i (D i f) x)*g x
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => int1 i),integral_finsetSum _ (fun i _ => int2 i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ibp hf (D_smooth hg i) (D_compact hs i),ibp (D_smooth hf i) hg hs,neg_neg]

private def quad (x : Y k) := (x (0 : Fin (k+1)))^2

private theorem lap_quad (x : Y k) : lap quad x = 2 := by
  let L : Y k →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (k+1))
  have hL (i : Fin (k+1)) : L (coordinateVector i) = if i=0 then 1 else 0 := by
    by_cases hi : i=0 <;> simp [L,coordinateVector,EuclideanSpace.single_apply,hi,eq_comm]
  have hD (i : Fin (k+1)) : D i quad = fun y : Y k => 2 * L y * (L (coordinateVector i)) := by
    funext y
    have H := ((L.hasFDerivAt (x:=y)).mul (L.hasFDerivAt (x:=y))).fderiv
    change fderiv ℝ (fun z : Y k => L z ^ 2) y (coordinateVector i) = _
    rw [show (fun z : Y k => L z^2) = (⇑L * ⇑L) from by funext z; simp [pow_two],H]
    simp
    ring
  change ∑ i, D i (D i quad) x = 2
  have he (i : Fin (k+1)) : D i (D i quad) x = if i=0 then 2 else 0 := by
    rw [hD]
    have H := (((L.hasFDerivAt (x:=x)).const_mul 2).mul_const (L (coordinateVector i))).fderiv
    unfold D
    rw [H]
    by_cases hi : i=0 <;> simp [hL,hi]
  simp [he]

private theorem nonzero_integral {g : Y k → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (hge : ∀ x, 0 ≤ g x) {a : Y k} (hn : g a ≠ 0) : (∫ x, g x) ≠ 0 := by
  intro H
  have hae := (integral_eq_zero_iff_of_nonneg hge (hg.integrable_of_hasCompactSupport hs)).mp H
  have he : g = fun _ => 0 := (Continuous.ae_eq_iff_eq volume hg continuous_const).mp hae
  exact hn (congrFun he a)

def nonlinearWeight (χ : Y k → ℝ) (y : Y k) := χ y ^ 2 - χ y

/-- Two fixed transverse evaluations can remove horizontal convection while
retaining transverse diffusion. Smooth compact cutoffs in [0,1] with a unit
core always have such a probe, in every positive transverse dimension. -/
theorem exists_collar_probe {χ : Y k → ℝ} (hf : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (h0 : χ 0 = 1) :
    ∃ (y z : Y k) (a b : ℝ), a*nonlinearWeight χ y+b*nonlinearWeight χ z=0 ∧
      a*lap χ y + b*lap χ z ≠ 0 := by
  have hc : (∫ x, χ x) ≠ 0 := nonzero_integral hf.continuous hs (fun y => (hχ y).1) (by rw [h0]; norm_num)
  have hk : ∃ z, lap χ z ≠ 0 := by
    by_contra! h
    have hq : ContDiff ℝ ∞ (@quad k) := by unfold quad; exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k+1))).contDiff.pow 2)
    have H := lap_dual hq hf hs
    simp only [h,mul_zero,integral_zero,lap_quad,integral_const_mul] at H
    exact hc (by linarith)
  obtain ⟨z,hz⟩ := hk
  by_cases hn : ∀ y, nonlinearWeight χ y = 0
  · exact ⟨z,z,1,0,by simp [hn],by simpa using hz⟩
  push_neg at hn
  obtain ⟨y,hy⟩ := hn
  have hneg (x : Y k) : 0 ≤ -(nonlinearWeight χ x) := by
    obtain ⟨h₁,h₂⟩ := hχ x
    unfold nonlinearWeight; nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
  have hsA : HasCompactSupport (fun x => -(nonlinearWeight χ x)) := by
    have hh : HasCompactSupport (χ*χ-χ) := hs.mul_right.sub hs
    simp only [nonlinearWeight,pow_two]
    exact hh.neg
  have hA := nonzero_integral (g := fun x => -(nonlinearWeight χ x))
    ((hf.continuous.pow 2).sub hf.continuous).neg hsA hneg (neg_ne_zero.mpr hy)
  have hB := lap_dual (f := fun _ => (1:ℝ)) contDiff_const hf hs
  have hB0 : ∫ x, lap χ x = 0 := by simpa [lap] using hB
  by_contra! H
  have rank (x : Y k) : nonlinearWeight χ y * lap χ x = lap χ y * nonlinearWeight χ x := by
    have HH := H y x (-(nonlinearWeight χ x)) (nonlinearWeight χ y) (by ring)
    linarith
  have HI := congrArg (fun f : Y k → ℝ => ∫ x, f x) (funext rank)
  simp only [integral_const_mul,hB0,mul_zero] at HI
  have hA0 : (∫ x, nonlinearWeight χ x) ≠ 0 := by simpa only [integral_neg,neg_ne_zero] using hA
  have hy0 : lap χ y = 0 := (mul_eq_zero.mp HI.symm).resolve_right hA0
  have HH := rank z
  rw [hy0,zero_mul] at HH
  exact hz ((mul_eq_zero.mp HH).resolve_left hy)

end
end AttackOnStokes.Bridges.M9_8

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

def observe (y z : Y k) (a b : ℝ) (F : VF k) : Velocity 2 :=
  fun q => a • (F (q.1,q.2,y)).1 + b • (F (q.1,q.2,z)).1

def increment (ν : ℝ) (u : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ) (c : Correction k) : VF k :=
  correctedForce ν u p χ c - productResidual ν (localized χ u) (localizedPressure χ p)

private theorem observe_continuous {F : VF k} (h : Continuous F) (y z : Y k) (a b : ℝ) :
    Continuous (observe y z a b F) := by
  let L (w : Y k) : (ℝ × X) → ℝ × XY k := fun q => (q.1,q.2,w)
  have hc (w : Y k) : Continuous (L w) := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact ((continuous_fst.comp (h.comp (hc y))).const_smul a).add ((continuous_fst.comp (h.comp (hc z))).const_smul b)

theorem observe_bare {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (y z : Y k) (a b : ℝ) (hkill : a*nonlinearWeight χ y+b*nonlinearWeight χ z=0)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) :
    observe y z a b (productResidual ν (localized χ u) (localizedPressure χ p)) (t,x) =
      (a*χ y+b*χ z) • f (t,x) - (ν*(a*lap χ y + b*lap χ z)) • u (t,x) := by
  have H := (localizedConclusion hν hsource hχ hs hnear ht x).2.2.1
  have hrow (w : Y k) : (productResidual ν (localized χ u) (localizedPressure χ p) (t,x,w)).1 =
      χ w • f (t,x) + nonlinearWeight χ w • advection u t x - (ν*lap χ w) • u (t,x) := (H w).1
  unfold observe
  simp only [hrow]
  calc
    _ = (a*χ y+b*χ z) • f (t,x) - (ν*(a*lap χ y + b*lap χ z)) • u (t,x) +
      (a*nonlinearWeight χ y+b*nonlinearWeight χ z) • advection u t x := by module
    _ = _ := by rw [hkill,zero_smul,add_zero]

/-- Every admissible extension of the corrected force must hide a cofinally
unbounded horizontal residual increment at two fixed transverse slices.
This follows directly from the pinned compact physical core blowup. -/
theorem correction_must_be_unbounded {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) :
    ∃ (y z : Y k) (a b : ℝ) (L : Set X), IsCompact L ∧
      ∀ (c : Correction k) (G : VF k), Continuous G →
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ z, correctedForce ν u p χ c (t,z) = G (t,z)) →
      ∀ s ∈ Ico (0:ℝ) 1, ∀ M : ℝ, 0 ≤ M → ∃ t ∈ Ioo s 1, ∃ x ∈ L, M < ‖observe y z a b (increment ν u p χ c) (t,x)‖ := by
  obtain ⟨y,z,a,b,hkill,hkeep⟩ := exists_collar_probe hχ hs hrange hnear.eq_of_nhds
  obtain ⟨hc,rest,hi⟩ := hsource
  obtain ⟨L,hL,hblow⟩ := (M9_4R.nativeSeed hν hc rest hi).terminal_blowup
  refine ⟨y,z,a,b,L,hL,?_⟩
  intro c G hGc hG s hst M hM
  let A := a*χ y+b*χ z
  let D := ν*(a*lap χ y + b*lap χ z)
  let W := observe y z a b G - A • f
  have hW : Continuous W := (observe_continuous hGc y z a b).sub (hc.force_smooth.continuous.const_smul A)
  obtain ⟨B,hB⟩ := (isCompact_Icc (α:=ℝ) (a:=0) (b:=1) |>.prod hL).exists_bound_of_continuousOn hW.continuousOn
  have hD : 0 < ‖D‖ := norm_pos_iff.mpr (mul_ne_zero hν.ne' hkeep)
  obtain ⟨t,htt,x,hx,hu⟩ := hblow s hst ((M+|B|+1)/‖D‖) (by positivity)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hst.1.trans_lt htt.1,htt.2⟩
  refine ⟨t,htt,x,hx,?_⟩
  have hrow := observe_bare hν ⟨hc,rest,hi⟩ hχ hs hnear y z a b hkill ht x
  have hobs : observe y z a b (increment ν u p χ c) (t,x) = W (t,x) + D • u (t,x) := by
    change a • ((correctedForce ν u p χ c (t,x,y)).1 - _) + b • ((correctedForce ν u p χ c (t,x,z)).1 - _) = _
    rw [hG t ht (x,y),hG t ht (x,z)]
    change _ = (a • (G (t,x,y)).1 + b • (G (t,x,z)).1 - A • f (t,x)) + D • u (t,x)
    change a • _ + b • _ = A • f (t,x) - D • u (t,x) at hrow
    rw [smul_sub,smul_sub]
    rw [show A • f (t,x) = (a • _ + b • _) + D • u (t,x) from (eq_sub_iff_add_eq.mp hrow).symm]
    abel
  have hb : ‖W (t,x)‖ ≤ |B| := (hB _ ⟨⟨ht.1.le,ht.2.le⟩,hx⟩).trans (le_abs_self _)
  have hl := (div_lt_iff₀ hD).mp hu
  change M+|B|+1 < ‖u (t,x)‖ * ‖D‖ at hl
  have hnorm := norm_sub_le (W (t,x)+D • u (t,x)) (W (t,x))
  rw [add_sub_cancel_left,norm_smul] at hnorm
  rw [hobs]
  linarith [mul_comm ‖D‖ ‖u (t,x)‖]

theorem uncorrected_force_has_no_continuous_extension {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) :
    ¬ ∃ G : VF k, Continuous G ∧ ∀ t ∈ Ioo (0:ℝ) 1, ∀ z, correctedForce ν u p χ ⟨0,0⟩ (t,z) = G (t,z) := by
  rintro ⟨G,hGc,hG⟩
  obtain ⟨y,z,a,b,L,_,h⟩ := correction_must_be_unbounded hν hsource hχ hs hnear hrange
  obtain ⟨t,_,x,_,H⟩ := h ⟨0,0⟩ G hGc hG 0 ⟨le_rfl,zero_lt_one⟩ 0 le_rfl
  simpa [increment,correctedForce,observe] using H

end
end AttackOnStokes.Bridges.M9_8
