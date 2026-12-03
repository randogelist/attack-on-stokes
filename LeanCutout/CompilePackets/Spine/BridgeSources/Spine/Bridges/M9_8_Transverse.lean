import Spine.Bridges.M9_8_Collar

/-! Necessary velocity changes for a solenoidal Euclidean transverse repair. -/

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal

/-- In a single extra dimension, a solenoidal correction with zero horizontal
part is constant on every transverse line. -/
theorem transverse_line_constant {U : VF 0} {t : ℝ} (hsm : ContDiff ℝ ∞ (fun z : XY 0 => U (t,z)))
    (hdiv : ∀ x y, divergence U t x y = 0) (hhor : ∀ z, (U (t,z)).1 = 0)
    (x : X) (y : Y 0) : (U (t,x,y)).2 = (U (t,x,(0 : Y 0))).2 := by
  let f : Y 0 → Y 0 := fun b => (U (t,x,b)).2
  have hf : ContDiff ℝ ∞ f := (hsm.comp (contDiff_const.prodMk contDiff_id)).snd
  have H (b : Y 0) : fderiv ℝ f b = 0 := by
    have Hbasis : (fderiv ℝ f b (coordinateVector 0)) 0 = 0 := by
      have hh := hdiv x b
      simpa [divergence,hhor,f,Fin.sum_univ_one] using hh
    have hz : fderiv ℝ f b (coordinateVector 0) = 0 := by
      ext i
      have hi : i = 0 := by omega
      simpa [hi] using Hbasis
    apply ContinuousLinearMap.ext
    intro w
    have hw : w = w 0 • coordinateVector (0 : Fin 1) := by
      ext i
      have hi : i = 0 := by omega
      simp [hi,coordinateVector]
    calc
      fderiv ℝ f b w = fderiv ℝ f b (w 0 • coordinateVector 0) := congrArg _ hw
      _ = 0 := by rw [map_smul,hz,smul_zero]
  have C : f = (fun _ => f 0) :=
    eq_of_fderiv_eq (hf.differentiable (by simp)) (differentiable_const _) (fun b => by simp [H b]) 0 rfl
  exact congrFun C y

/-- In pure four-space a successful correction must change a seed-direction
velocity component arbitrarily close to the terminal time. -/
theorem horizontal_velocity_change_cofinal_four {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y 0 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) {c : Correction 0} (hc : allowed c) {G : VF 0}
    (hG : extendsOn ν u p χ c G) {s : ℝ} (hst : s ∈ Ico (0:ℝ) 1) :
    ∃ t ∈ Ioo s 1, ∃ z, (c.h (t,z)).1 ≠ 0 := by
  by_contra! h
  obtain ⟨t,ht,z,hz⟩ := velocity_change_cofinal hν hsource hχ hs hnear hrange hc hG hst
  have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨hst.1.trans_lt ht.1,ht.2⟩
  have hsm : ContDiff ℝ ∞ (fun a : XY 0 => c.h (t,a)) :=
    hc.1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht0,trivial⟩)
  obtain ⟨r,hr,hcore⟩ := hc.2.2.2.2
  apply hz
  apply Prod.ext (h t ht z)
  have he := transverse_line_constant hsm (hc.2.2.1 t ht0) (h t ht) z.1 z.2
  simpa [hcore t ht0 z.1 0 (by simpa using hr)] using he

end
end AttackOnStokes.Bridges.M9_8

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

/-- A differentiable radial transverse correction cannot be both divergence
free and nonzero. Its scalar coefficient may vary with direction. -/
theorem radial_transverse_zero {a : Y k → ℝ} (ha : Differentiable ℝ a)
    (hdiv : ∀ y, (∑ j, (fderiv ℝ (fun b : Y k => a b • b) y (coordinateVector j)) j) = 0)
    (y : Y k) : a y = 0 := by
  have E (b : Y k) : (k + 1 : ℝ) * a b + fderiv ℝ a b b = 0 := by
    have H := hdiv b
    have hb : ∀ j : Fin (k+1), (fderiv ℝ (fun v : Y k => a v • v) b (coordinateVector j)) j =
        a b + (b j) * fderiv ℝ a b (coordinateVector j) := by
      intro j
      have hh := ((ha b).hasFDerivAt.smul (hasFDerivAt_id b)).fderiv
      change ((fderiv ℝ (a • (id : Y k → Y k)) b (coordinateVector j)) j) = _
      rw [hh]
      simp [coordinateVector,mul_comm]
    have hsum : (∑ j, b j • coordinateVector j) = b := by
      ext l
      simp [coordinateVector,Pi.single_apply,apply_ite]
    simp only [hb,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
    have hadd := congrArg (fderiv ℝ a b) hsum
    simp only [map_sum,map_smul,smul_eq_mul] at hadd
    rw [← hadd]
    exact H
  let g (r : ℝ) := r^(k+1)*a (r • y)
  have Hd (r : ℝ) : HasDerivAt g 0 r := by
    have hline : HasDerivAt (fun r : ℝ => r • y) y r := by
      simpa using (hasDerivAt_id r).smul_const y
    have d := (((hasDerivAt_id r).pow (k+1)).mul (((ha _).hasFDerivAt).comp_hasDerivAt r hline))
    have he := E (r • y)
    rw [map_smul, smul_eq_mul] at he
    convert d using 1
    all_goals try rfl
    simp only [id_eq,Function.comp_apply,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    rw [pow_succ]
    linear_combination -(r^k) * he
  have C := is_const_of_deriv_eq_zero (fun r => (Hd r).differentiableAt) (fun r => (Hd r).deriv) (1:ℝ) 0
  simpa [g] using C

end
end AttackOnStokes.Bridges.M9_8

namespace AttackOnStokes.Bridges.M9_8
noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal
variable {k : ℕ}

/-- A transverse-only solenoidal correction that vanishes on the core and
points along the transverse radius everywhere vanishes throughout the slice. -/
theorem radial_slice_zero {U : VF k} {t : ℝ} (hsm : ContDiff ℝ ∞ (fun z : XY k => U (t,z)))
    (hdiv : ∀ x y, divergence U t x y = 0) (hhor : ∀ z, (U (t,z)).1 = 0)
    {r : ℝ} (hr : 0 < r) (hcore : ∀ x y, ‖y‖ < r → U (t,x,y) = 0)
    (hrad : ∀ x y, ∃ d : ℝ, (U (t,x,y)).2 = d • y)
    (x : X) (y : Y k) : U (t,x,y) = 0 := by
  let V (b : Y k) := (U (t,x,b)).2
  have hV : ContDiff ℝ ∞ V := (hsm.comp (contDiff_const.prodMk contDiff_id)).snd
  let a (b : Y k) := ⟪V b,b⟫_ℝ / ⟪b,b⟫_ℝ
  have ha : Differentiable ℝ a := by
    intro b
    by_cases h : b = 0
    · subst b
      have he : a =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Y k) hr] with w hw
        have hn : ‖w‖ < r := by simpa [Metric.mem_ball] using hw
        simp [a,V,hcore x w hn]
      exact (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq he
    · have hnum : DifferentiableAt ℝ (fun w : Y k => ⟪V w,w⟫_ℝ) b :=
        (hV.differentiable (by simp) b).inner ℝ differentiableAt_id
      have hden : DifferentiableAt ℝ (fun w : Y k => ⟪w,w⟫_ℝ) b :=
        differentiableAt_id.inner ℝ differentiableAt_id
      have hne : ⟪b,b⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr h
      have hi := (differentiableAt_inv hne).comp (f := fun w : Y k => ⟪w,w⟫_ℝ) b hden
      simpa only [a,div_eq_mul_inv,Function.comp_def,Pi.mul_def] using hnum.mul hi
  have hav (b : Y k) : V b = a b • b := by
    obtain ⟨d,hd⟩ := hrad x b
    change V b = d • b at hd
    by_cases h : b = 0
    · simpa [h] using hd
    · have hden : ⟪b,b⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr h
      change V b = (⟪V b,b⟫_ℝ / ⟪b,b⟫_ℝ) • b
      rw [hd,real_inner_smul_left,mul_div_cancel_right₀ _ hden]
  have hder (b : Y k) : (∑ j, (fderiv ℝ (fun w : Y k => a w • w) b (coordinateVector j)) j) = 0 := by
    have hh := hdiv x b
    have HV : (fun w : Y k => a w • w) = V := funext (fun z => (hav z).symm)
    simpa [HV,V,divergence,hhor] using hh
  apply Prod.ext (hhor _)
  change V y = 0
  rw [hav,radial_transverse_zero ha hder,zero_smul]

/-- Every successful repair must change the horizontal velocity or add a
transverse component outside the radial line on every terminal interval. -/
theorem horizontal_or_nonradial_cofinal {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X} (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩)
    {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    (hrange : ∀ y, χ y ∈ Icc (0:ℝ) 1) {c : Correction k} (hc : allowed c) {G : VF k}
    (hG : extendsOn ν u p χ c G) {s : ℝ} (hst : s ∈ Ico (0:ℝ) 1) :
    ∃ t ∈ Ioo s 1, ∃ z, (c.h (t,z)).1 ≠ 0 ∨ ¬∃ d : ℝ, (c.h (t,z)).2 = d • z.2 := by
  by_contra! h
  obtain ⟨t,ht,z,hz⟩ := velocity_change_cofinal hν hsource hχ hs hnear hrange hc hG hst
  have ht0 : t ∈ Ioo (0:ℝ) 1 := ⟨hst.1.trans_lt ht.1,ht.2⟩
  have hsm : ContDiff ℝ ∞ (fun a : XY k => c.h (t,a)) :=
    hc.1.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht0,trivial⟩)
  obtain ⟨r,hr,hcore⟩ := hc.2.2.2.2
  exact hz (radial_slice_zero hsm (hc.2.2.1 t ht0) (fun w => (h t ht w).1) hr
    (hcore t ht0) (fun x y => (h t ht (x,y)).2) z.1 z.2)

end
end AttackOnStokes.Bridges.M9_8
