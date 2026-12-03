import Spine.Bridges.M9_8

/-! # M9.8 · Subtracting the two physical equations on the Euclidean product -/

namespace AttackOnStokes.Bridges.M9_8

noncomputable section

open Set Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace

variable {k : ℕ}

private theorem lap_sub_fields {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : DomainSpace d → E} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : DomainSpace d) :
    lap (fun y => a y - b y) x = lap a x - lap b x := by
  unfold lap
  simp_rw [fderiv_fun_sub (ha.differentiable (by simp) _) (hb.differentiable (by simp) _),
    _root_.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sub ((spatial_partial_contDiff ha i).differentiable (by simp) x)
    ((spatial_partial_contDiff hb i).differentiable (by simp) x)]
  rfl

private theorem gradient_sub_fields {d : ℕ} {a b : DomainSpace d → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : DomainSpace d) :
    grad (fun y => a y - b y) x = grad a x - grad b x := by
  simp only [grad, fderiv_fun_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x),
    _root_.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The spatial directional derivative in both blocks of the physical product. -/
def advectField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : VF k) (a : ℝ × XY k → E) (t : ℝ) (x : X) (y : Y k) : E :=
  fderiv ℝ (fun x' => a (t,x',y)) x (V (t,x,y)).1 +
    fderiv ℝ (fun y' => a (t,x,y')) y (V (t,x,y)).2

private theorem smooth_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ × XY k → E} (ha : ContDiffOn ℝ ∞ a (pretime k)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (y : Y k) : ContDiff ℝ ∞ (fun x => a (t,x,y)) :=
  ha.comp_contDiff (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)) (fun _ => ⟨ht,trivial⟩)

private theorem smooth_y {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ × XY k → E} (ha : ContDiffOn ℝ ∞ a (pretime k)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (x : X) : ContDiff ℝ ∞ (fun y => a (t,x,y)) :=
  ha.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)) (fun _ => ⟨ht,trivial⟩)

private theorem diff_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ × XY k → E} (ha : ContDiffOn ℝ ∞ a (pretime k)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (x : X) (y : Y k) : DifferentiableAt ℝ (fun r => a (r,x,y)) t := by
  have H := ha.contDiffAt (x := (t,x,y)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)
  exact (H.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

/-- Subtraction retains transport by the second velocity and the derivative
of the first field in the direction of the velocity difference. -/
private theorem component_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (U V : VF k) {a b : ℝ × XY k → E} (ha : ContDiffOn ℝ ∞ a (pretime k))
    (hb : ContDiffOn ℝ ∞ b (pretime k)) {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) (y : Y k) :
    component ν U a t x y - component ν V b t x y =
      component ν V (a-b) t x y + advectField (U-V) a t x y := by
  have ax := smooth_x ha ht y
  have bx := smooth_x hb ht y
  have ay := smooth_y ha ht x
  have by' := smooth_y hb ht x
  simp only [component, advectField, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    fderiv_fun_sub (diff_time ha ht x y) (diff_time hb ht x y),
    fderiv_fun_sub (ax.differentiable (by simp) x) (bx.differentiable (by simp) x),
    fderiv_fun_sub (ay.differentiable (by simp) y) (by'.differentiable (by simp) y),
    lap_sub_fields ax bx x, lap_sub_fields ay by' y, _root_.sub_apply, map_sub, smul_add, smul_sub]
  abel

/-- Momentum equation of the difference. Transport acts along the comparison
velocity. The remaining convection differentiates the corrected lift in the
direction of the difference. Both pressure-gradient blocks are retained. -/
def relativeMomentum (ν : ℝ) (U V : VF k) (P Q : PF k) : VF k := fun z =>
  (component ν V (fun w => ((U-V) w).1) z.1 z.2.1 z.2.2 +
     advectField (U-V) (fun w => (U w).1) z.1 z.2.1 z.2.2 +
     grad (fun a => (P-Q) (z.1,a,z.2.2)) z.2.1,
   component ν V (fun w => ((U-V) w).2) z.1 z.2.1 z.2.2 +
     advectField (U-V) (fun w => (U w).2) z.1 z.2.1 z.2.2 +
     grad (fun b => (P-Q) (z.1,z.2.1,b)) z.2.2)

private theorem relativeMomentum_eq_difference {ν : ℝ} {U V : VF k} {P Q : PF k}
    (hu : ContDiffOn ℝ ∞ U (pretime k)) (hv : ContDiffOn ℝ ∞ V (pretime k))
    (hp : ContDiffOn ℝ ∞ P (pretime k)) (hq : ContDiffOn ℝ ∞ Q (pretime k))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) (y : Y k) :
    relativeMomentum ν U V P Q (t,x,y) =
      productResidual ν U P (t,x,y) - productResidual ν V Q (t,x,y) := by
  apply Prod.ext
  · have H := component_difference ν U V hu.fst hv.fst ht x y
    change component ν V _ t x y + advectField (U-V) _ t x y + grad _ x =
      (component ν U _ t x y + grad _ x) - (component ν V _ t x y + grad _ x)
    erw [← H, gradient_sub_fields (smooth_x hp ht y) (smooth_x hq ht y) x]
    abel
  · have H := component_difference ν U V hu.snd hv.snd ht x y
    change component ν V _ t x y + advectField (U-V) _ t x y + grad _ y =
      (component ν U _ t x y + grad _ y) - (component ν V _ t x y + grad _ y)
    erw [← H, gradient_sub_fields (smooth_y hp ht x) (smooth_y hq ht x) y]
    abel

/-- The actual smooth competitor and corrected lift satisfy the homogeneous
difference equation at each preterminal point where they share the extended
physical force. No relative balance or energy estimate is assumed. -/
theorem corrected_relative_momentum {ν : ℝ} {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {c : Correction k} (hc : allowed c) {G : VF k} (hG : extendsOn ν u p χ c G)
    (v : Competitor ν G) {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) (y : Y k) :
    relativeMomentum ν (localized χ u + c.h) v.v (localizedPressure χ p + c.q) v.q (t,x,y) = 0 := by
  have hmap (z : ℝ × XY k) (hz : z ∈ pretime k) :
      (z.1,z.2.1) ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set X) := ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩
  have emb : ContDiff ℝ ∞ (fun z : ℝ × XY k => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have cut : ContDiff ℝ ∞ (fun z : ℝ × XY k => χ z.2.2) :=
    hχ.comp (contDiff_snd.comp contDiff_snd)
  have hu : ContDiffOn ℝ ∞ (localized χ u) (pretime k) :=
    (cut.contDiffOn.smul (hsource.1.velocity_smooth.comp emb.contDiffOn hmap)).prodMk contDiffOn_const
  have hp : ContDiffOn ℝ ∞ (localizedPressure χ p) (pretime k) :=
    cut.contDiffOn.mul (hsource.1.pressure_smooth.comp emb.contDiffOn hmap)
  have hin : pretime k ⊆ Ici (0 : ℝ) ×ˢ univ := fun z hz => ⟨hz.1.1.le,trivial⟩
  erw [relativeMomentum_eq_difference (ν := ν) (hu.add hc.1) (v.velocity_smooth.mono hin)
    (hp.add hc.2.1) (v.pressure_smooth.mono hin) ht x y]
  exact sub_eq_zero.mpr ((hG.2 t ht (x,y)).trans (v.equation t ht.1 (x,y)).symm)

end

end AttackOnStokes.Bridges.M9_8
