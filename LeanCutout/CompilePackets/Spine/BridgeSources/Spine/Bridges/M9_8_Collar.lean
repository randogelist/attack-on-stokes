import Spine.Bridges.M9_8
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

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

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

private theorem dual_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun a => fderiv ℝ f a v) x w = fderiv ℝ (fun a => fderiv ℝ f a w) x v := by
  have sm : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he (v w : E) : fderiv ℝ (fun a => fderiv ℝ f a v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact congrArg (fun A : E →L[ℝ] ℝ => A w) (L.hasFDerivAt.comp x ((sm.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [he,he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)) w v

def spatialPair {d : ℕ} (a b : DomainSpace d) := ∑ i, a i*b i

theorem grad_coordinate {d : ℕ} (p : DomainSpace d → ℝ) (x : DomainSpace d) (i : Fin (d+1)) :
    grad p x i = fderiv ℝ p x (coordinateVector i) := by
  simp [grad,coordinateVector,Pi.single_apply,apply_ite]

theorem total_vertical (p : XY k → ℝ) (hp : ContDiff ℝ ∞ p) (x : X) (y w : Y k) :
    fderiv ℝ p (x,y) (0,w) = spatialPair w (grad (fun b => p (x,b)) y) := by
  let L : Y k →L[ℝ] XY k := ContinuousLinearMap.inr ℝ X (Y k)
  have prod : HasFDerivAt (fun b : Y k => (x,b)) L y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have he := ((hp.differentiable (by simp) (x,y)).hasFDerivAt.comp y prod).fderiv
  have hw : w = ∑ i, w i • coordinateVector i := by
    ext j; simp [coordinateVector,Pi.single_apply,apply_ite]
  change ((fderiv ℝ p (x,y)).comp L) w = _
  rw [←he]
  change fderiv ℝ (fun b => p (x,b)) y w = _
  conv_lhs => rw [hw,map_sum]
  simp only [map_smul,smul_eq_mul,spatialPair,grad_coordinate]

private theorem horizontal_component (p : XY k → ℝ) (hp : ContDiff ℝ ∞ p)
    (x : X) (y : Y k) (v : X) :
    fderiv ℝ (fun a => p (a,y)) x v = fderiv ℝ p (x,y) (v,0) := by
  let L : X →L[ℝ] XY k := ContinuousLinearMap.inl ℝ X (Y k)
  have prod : HasFDerivAt (fun a : X => (a,y)) L x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact congrArg (fun A : X →L[ℝ] ℝ => A v) (((hp.differentiable (by simp) (x,y)).hasFDerivAt.comp x prod).fderiv)

/-- A smooth vertical force uniformly bounds differences of the horizontal
pressure gradient between any two fixed transverse slices, up to terminal time.
The spatial pressure itself only needs to be smooth preterminally. -/
theorem pressure_coordinate_difference {s : ℝ} {P : PF k} {G : VF k} (hG : ContDiff ℝ ∞ G)
    (hP : ∀ t ∈ Ioo s 1, ContDiff ℝ ∞ (fun w : XY k => P (t,w)))
    (hver : ∀ t ∈ Ioo s 1, ∀ (x : X) (y : Y k),
      grad (fun b => P (t,x,b)) y = (G (t,x,y)).2)
    {K : Set X} (hK : IsCompact K) (y z : Y k) (i : Fin 3) :
    ∃ B : ℝ, ∀ t ∈ Ioo s 1, ∀ x ∈ K,
    ‖grad (fun a => P (t,a,y)) x i - grad (fun a => P (t,a,z)) x i‖ ≤ B := by
  let w := y-z
  let v : X := coordinateVector i
  let R (q : ℝ × XY k) := spatialPair w (G q).2
  have hR : ContDiff ℝ ∞ R := by
    unfold R spatialPair
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp hG))
  let C (q : (ℝ × X) × ℝ) := fderiv ℝ R (q.1.1,q.1.2,z+q.2 • w) (0,(v,0))
  have hC : Continuous C := by
    have he : Continuous (fun q : ℝ × XY k => fderiv ℝ R q (0,(v,0))) :=
      (ContinuousLinearMap.apply ℝ ℝ (0,(v,(0:Y k)))).continuous.comp (hR.continuous_fderiv (by simp))
    exact he.comp (by fun_prop)
  obtain ⟨B,hB⟩ := (((isCompact_Icc (a:=s) (b:=1)).prod hK).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨B,?_⟩
  intro t ht x hx
  let p (u : XY k) := P (t,u)
  have hp := hP t ht
  have hs : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
  let A (b : XY k) := fderiv ℝ p b (v,0)
  have hA : ContDiff ℝ ∞ A := (ContinuousLinearMap.apply ℝ ℝ (v,(0:Y k))).contDiff.comp hs
  have hv : (fun b : XY k => fderiv ℝ p b (0,w)) = fun b => R (t,b) := by
    funext ⟨x₁,y₁⟩
    rw [total_vertical p hp x₁ y₁ w,hver t ht]
  have hor (b : XY k) : fderiv ℝ A b (0,w) = fderiv ℝ R (t,b) (0,(v,0)) := by
    change fderiv ℝ (fun b => fderiv ℝ p b (v,0)) b (0,w) = _
    rw [dual_mixed hp,hv]
    let L := ContinuousLinearMap.inr ℝ ℝ (XY k)
    have hprod : HasFDerivAt (fun z : XY k => (t,z)) L b :=
      (hasFDerivAt_const t b).prodMk (hasFDerivAt_id b)
    exact congrArg (fun Z : XY k →L[ℝ] ℝ => Z (v,0)) (((hR.differentiable (by simp) (t,b)).hasFDerivAt.comp b hprod).fderiv)
  have along (r : ℝ) : HasDerivAt (fun s : ℝ => A (x,z+s • w)) (C ((t,x),r)) r := by
    have line : HasDerivAt (fun s : ℝ => (x,z+s • w)) ((0:X),w) r := by
      simpa only [id_eq,one_smul] using (hasDerivAt_const r x).prodMk (((hasDerivAt_id r).smul_const w).const_add z)
    have H := (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r line
    rw [hor] at H
    exact H
  have H := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=1)
    (fun r _ => (along r).hasDerivWithinAt)
    (fun r hr => hB ((t,x),r) ⟨⟨⟨ht.1.le,ht.2.le⟩,hx⟩,⟨hr.1,hr.2.le⟩⟩) 1 ⟨zero_le_one,le_rfl⟩
  simp only [one_smul,zero_smul,add_zero,sub_zero,mul_one] at H
  have he : z+w=y := by dsimp [w]; abel
  rw [he] at H
  rw [grad_coordinate,grad_coordinate]
  change ‖fderiv ℝ (fun a => p (a,y)) x v - fderiv ℝ (fun a => p (a,z)) x v‖ ≤ _
  rw [horizontal_component p hp,horizontal_component p hp]
  exact H

end
end AttackOnStokes.Bridges.M9_8

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

private theorem flat_lap {χ : Y k → ℝ} {y : Y k} {c : ℝ} (h : χ =ᶠ[𝓝 y] fun _ => c) : lap χ y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : (fun b => fderiv ℝ χ b (coordinateVector i)) =ᶠ[𝓝 y] 0 := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with b hb
    simp [hb]
  rw [he.fderiv_eq]; simp

private theorem stencil {χ : Y k → ℝ} (hf : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hnear : χ =ᶠ[𝓝 0] fun _ => 1) (hr : ∀ y, χ y ∈ Icc (0:ℝ) 1) :
    ∃ (y : Fin 4 → Y k) (a : Fin 4 → ℝ), (∑ i, a i) = 0 ∧ (∑ i, a i*χ (y i))=0 ∧
      (∑ i, a i*nonlinearWeight χ (y i))=0 ∧ (∑ i, a i*lap χ (y i)) ≠ 0 := by
  obtain ⟨y,z,a,b,hc,hd⟩ := exists_collar_probe hf hs hr hnear.eq_of_nhds
  obtain ⟨out,hout⟩ : ∃ q, q ∉ tsupport χ := by
    by_contra! h
    exact hs.ne_univ (Set.eq_univ_of_forall h)
  have he : χ =ᶠ[𝓝 out] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hout] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  let c := -(a*χ y+b*χ z)
  refine ⟨![y,z,0,out],![a,b,c,-a-b-c],?_,?_,?_,?_⟩
  · simp [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four,c,hnear.eq_of_nhds,he.eq_of_nhds]
  · simpa [Fin.sum_univ_four,nonlinearWeight,hnear.eq_of_nhds,he.eq_of_nhds] using hc
  · simpa [Fin.sum_univ_four,flat_lap hnear,flat_lap he] using hd

private theorem norm_le_sum_components {d : ℕ} (u : DomainSpace d) : ‖u‖ ≤ ∑ j, ‖u j‖ := by
  have he : u = ∑ j, u j • coordinateVector j := by
    ext j
    simp [coordinateVector,Pi.single_apply,apply_ite]
  calc
    ‖u‖ = ‖∑ j, u j • coordinateVector j‖ := congrArg norm he
    _ ≤ _ := norm_sum_le _ _
    _ = _ := by simp [coordinateVector,norm_smul]

private theorem grad_diff_bounded {s : ℝ} {P : PF k} {G : VF k} (hG : ContDiff ℝ ∞ G)
    (hP : ∀ t ∈ Ioo s 1, ContDiff ℝ ∞ (fun w : XY k => P (t,w)))
    (hver : ∀ t ∈ Ioo s 1, ∀ (x : X) (y : Y k),
      grad (fun b => P (t,x,b)) y = (G (t,x,y)).2)
    {K : Set X} (hK : IsCompact K) (y z : Y k) :
    ∃ B : ℝ, ∀ t ∈ Ioo s 1, ∀ x ∈ K,
      ‖grad (fun a => P (t,a,y)) x - grad (fun a => P (t,a,z)) x‖ ≤ B := by
  choose B hB using pressure_coordinate_difference hG hP hver hK y z
  exact ⟨∑ j, B j,fun t ht x hx => (norm_le_sum_components _).trans (Finset.sum_le_sum (fun j _ => hB j t ht x hx))⟩

private theorem grad_const_scale {d : ℕ} (g : DomainSpace d → ℝ) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (x : DomainSpace d) : grad (fun z => c*g z) x = c • grad g x := by
  ext i
  simp only [grad_coordinate,PiLp.smul_apply,smul_eq_mul]
  have H := ((hg.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv
  exact congrArg (fun L : DomainSpace d →L[ℝ] ℝ => L (coordinateVector i)) H

/-- No pressure choice, even one that becomes singular at the terminal time,
can turn the localized purely horizontal velocity into a solution driven by a
smooth force. A genuine repair must change the velocity. -/
theorem no_pressure_only_repair_after {s : ℝ} (hst : s ∈ Ico (0:ℝ) 1) {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) :
    ¬ ∃ (P : PF k) (G : VF k), (∀ t ∈ Ioo s 1, ContDiff ℝ ∞ (fun z : XY k => P (t,z))) ∧
      ContDiff ℝ ∞ G ∧ ∀ t ∈ Ioo s 1, ∀ z, productResidual ν (localized χ u) P (t,z) = G (t,z) := by
  rintro ⟨P,G,hP,hG,hEq⟩
  obtain ⟨y,a,ha,hA,hB,hD⟩ := stencil hχ hs hnear hrange
  have hver (t : ℝ) (ht : t ∈ Ioo s 1) (x : X) (y : Y k) : grad (fun b => P (t,x,b)) y = (G (t,x,y)).2 := by
    have H := congrArg Prod.snd (hEq t ht (x,y))
    change component ν (localized χ u) (fun _ => (0:Y k)) t x y + grad (fun b => P (t,x,b)) y = _ at H
    simpa [component,lap] using H
  have seed := M9_4R.nativeSeed hν hsource.1 hsource.2.1 hsource.2.2
  obtain ⟨T,hT,hblow⟩ := seed.terminal_blowup
  choose C hC using fun i : Fin 4 => grad_diff_bounded hG hP hver hT (y i) (0:Y k)
  let W (q : ℝ × X) := ∑ i, a i • (G (q.1,q.2,y i)).1
  have hW : Continuous W := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_fst.comp (hG.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).const_smul (a i)
  obtain ⟨J,hJ⟩ := ((isCompact_Icc (a:=s) (b:=1)).prod hT).exists_bound_of_continuousOn hW.continuousOn
  let L := ∑ i, ‖a i‖ * C i
  let D := ν * ∑ i, a i*lap χ (y i)
  have hD' : 0 < ‖D‖ := norm_pos_iff.mpr (mul_ne_zero hν.ne' hD)
  obtain ⟨t,htt,x,hx,hu⟩ := hblow s hst ((|J|+|L|+1)/‖D‖) (by positivity)
  have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨hst.1.trans_lt htt.1,htt.2⟩
  have hp : ContDiff ℝ ∞ (fun z : X => p (t,z)) :=
    hsource.1.pressure_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨ht0.1.le,htt.2⟩,trivial⟩)
  let V (w : Y k) := grad (fun b => P (t,b,w)) x
  have raw (w : Y k) : (G (t,x,w)).1 - V w = χ w • (f (t,x) - grad (fun b => p (t,b)) x) +
      nonlinearWeight χ w • advection u t x - (ν*lap χ w) • u (t,x) := by
    have bare := ((localizedConclusion hν hsource hχ hs hnear ht0 x).2.2.1 w).1
    have new := congrArg Prod.fst (hEq t htt (x,w))
    let op := component ν (localized χ u) (fun q => (localized χ u q).1) t x w
    change op + grad (fun b => χ w * p (t,b)) x = χ w • f (t,x) + nonlinearWeight χ w • advection u t x - (ν*lap χ w) • u (t,x) at bare
    rw [grad_const_scale _ hp] at bare
    change op + V w = _ at new
    rw [←new,add_sub_cancel_right,smul_sub]
    rw [show op = _ from eq_sub_of_add_eq bare]
    abel
  have eqn : W (t,x) - ∑ i, a i • V (y i) = -(D • u (t,x)) := by
    calc
      _ = ∑ i, a i • ((G (t,x,y i)).1 - V (y i)) := by simp [W,smul_sub,Finset.sum_sub_distrib]
      _ = ∑ i, a i • (χ (y i) • (f (t,x)-grad (fun b => p (t,b)) x) +
          nonlinearWeight χ (y i) • advection u t x - (ν*lap χ (y i)) • u (t,x)) :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun w : X => a i • w) (raw (y i)))
      _ = _ := by
        simp only [smul_sub,smul_add,smul_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_smul,
          hA,hB,zero_smul,zero_sub]
        have e : (∑ i, a i * (ν*lap χ (y i))) = D := by simp [D,Finset.mul_sum,mul_left_comm]
        rw [e]
        simp
  have sumV : (∑ i, a i • V (y i)) = ∑ i, a i • (V (y i)-V 0) := by
    simp [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,ha]
  have bound : ‖∑ i, a i • V (y i)‖ ≤ L := by
    rw [sumV]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC j t htt x hx) (norm_nonneg _)
  have H := norm_sub_le (W (t,x)) (∑ i, a i • V (y i))
  rw [eqn,norm_neg,norm_smul] at H
  have HJ := hJ (t,x) ⟨⟨htt.1.le,htt.2.le⟩,hx⟩
  have hl := (div_lt_iff₀ hD').mp hu
  change |J|+|L|+1 < ‖u (t,x)‖*‖D‖ at hl
  linarith [le_abs_self J,le_abs_self L,mul_comm ‖D‖ ‖u (t,x)‖]

end
end AttackOnStokes.Bridges.M9_8

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

private theorem residual_velocity_congr {s t ν : ℝ} {U V : VF k} (P : PF k)
    (h : ∀ r ∈ Ioo s 1, ∀ z, U (r,z) = V (r,z)) (ht : t ∈ Ioo s 1) (x : X) (y : Y k) :
    productResidual ν U P (t,x,y) = productResidual ν V P (t,x,y) := by
  have HC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : XY k → E) :
      component ν U (fun q => A (U q)) t x y = component ν V (fun q => A (V q)) t x y := by
    have Ht : (fun r : ℝ => A (U (r,x,y))) =ᶠ[𝓝 t] fun r => A (V (r,x,y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      rw [h r hr]
    simp only [component,Ht.fderiv_eq,h t ht]
  apply Prod.ext
  · exact congrArg (· + grad (fun a => P (t,a,y)) x) (HC Prod.fst)
  · exact congrArg (· + grad (fun b => P (t,x,b)) y) (HC Prod.snd)

/-- A successful repair must change the velocity on every terminal time tail,
even when it can choose its spatial pressure arbitrarily. -/
theorem velocity_change_cofinal {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) {c : Correction k} (hc : allowed c) {G : VF k}
    (hG : extendsOn ν u p χ c G) {s : ℝ} (hst : s ∈ Ico (0:ℝ) 1) :
    ∃ t ∈ Ioo s 1, ∃ z, c.h (t,z) ≠ 0 := by
  by_contra! h
  let P := localizedPressure χ p + c.q
  apply no_pressure_only_repair_after hst hν hsource hχ hs hnear hrange
  refine ⟨P,G,?_,hG.1.smooth,?_⟩
  · intro t ht
    have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨hst.1.trans_lt ht.1,ht.2⟩
    have hp : ContDiff ℝ ∞ (fun z : X => p (t,z)) :=
      hsource.1.pressure_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨ht0.1.le,ht.2⟩,trivial⟩)
    have hq : ContDiff ℝ ∞ (fun z : XY k => c.q (t,z)) :=
      hc.2.1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht0,trivial⟩)
    exact ((hχ.comp contDiff_snd).mul (hp.comp contDiff_fst)).add hq
  · intro t ht z
    have HV (t : ℝ) (ht : t ∈ Ioo s 1) (z : XY k) : (localized χ u + c.h) (t,z) = localized χ u (t,z) := by simp [h t ht z]
    exact (residual_velocity_congr P HV ht z.1 z.2).symm.trans (hG.2 t ⟨hst.1.trans_lt ht.1,ht.2⟩ z)

end
end AttackOnStokes.Bridges.M9_8
