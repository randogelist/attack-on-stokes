import MMSMPhysical.CXCore.main

/-!
LA-BX06. Pasting needs only a common right neighborhood. Restrict
the actual r5 fixed points by rescaling unit time, then compare by
the fourth-power response at the original viscosity.
-/

noncomputable section
open BTierLeanTreeMirror MeasureTheory Set
open scoped ENNReal Interval
set_option autoImplicit false

namespace MMSMPhysical.LocalNative

open CXCore
open CXCore.HeatKernel

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

abbrev Traj (A : Heat i ν) := A.toHeatKernel.Path

def Fixed (A : Heat i ν) (b : SpaceField i) (δ : ℝ) (x : Traj A) : Prop :=
  x = A.free δ b + (show Traj A from A.toHeatKernel.Q δ x x)

/-- Evaluate the packaged window equation once, in the physical fibre. -/
theorem fixed_iff {A : Heat i ν} {b : SpaceField i} {δ : ℝ} {x : Traj A}
    (hδ : 0 < δ) :
    Fixed A b δ x ↔ ∀ t : UnitTime,
      x t = A.S (δ * t.val) (A.lift b) +
        ∫ z in (0 : ℝ)..1, A.toHeatKernel.integrand δ x x t z := by
  let w : Traj A := A.free δ b + (show Traj A from A.toHeatKernel.Q δ x x)
  have hw (t : UnitTime) : w t = A.S (δ * t.val) (A.lift b) +
      ∫ z in (0 : ℝ)..1, A.toHeatKernel.integrand δ x x t z :=
    congrArg (fun q : A.B.X => A.S (δ * t.val) (A.lift b) + q)
      (A.toHeatKernel.Q_apply hδ x x t)
  change x = w ↔ _
  constructor
  · intro h t
    exact (congrArg (fun y : Traj A => y t) h).trans (hw t)
  · intro h
    exact ContinuousMap.ext fun t => (h t).trans (hw t).symm

def rescale (c : UnitTime) (t : UnitTime) : UnitTime :=
  ⟨c.val * t.val, mul_nonneg c.property.1 t.property.1,
    (mul_le_of_le_one_right c.property.1 t.property.2).trans c.property.2⟩

private theorem scale_earlier (c t : UnitTime) {z : ℝ} (hz : z ∈ uIcc (0 : ℝ) 1) :
    earlier (rescale c t) z = rescale c (earlier t z) := by
  rw [uIcc_of_le zero_le_one] at hz
  have hr : 1 - z^4 ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hz.1 hz.2), sub_le_self _ (by positivity)⟩
  have h (u : UnitTime) : (earlier u z).val = u.val * (1 - z^4) := by
    have hu : u.val * (1 - z^4) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg u.property.1 hr.1,
       (mul_le_of_le_one_right u.property.1 hr.2).trans u.property.2⟩
    unfold earlier
    rw [Set.projIcc_of_mem _ hu]
  apply Subtype.ext
  rw [h]
  change c.val * t.val * (1 - z^4) = c.val * (earlier t z).val
  rw [h, mul_assoc]

def shortenPath {A : Heat i ν} (x : Traj A) (c : UnitTime) : Traj A where
  toFun t := x (rescale c t)
  continuous_toFun := x.continuous.comp
    (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)

theorem shortenPath_bound {A : Heat i ν} (x : Traj A) (c : UnitTime) :
    ‖shortenPath (A := A) x c‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    x.norm_coe_le_norm (rescale c t)

theorem Fixed.restrict {A : Heat i ν} {b : SpaceField i} {δ : ℝ} {x : Traj A}
    (hx : Fixed A b δ x) (hδ : 0 < δ) (c : UnitTime) (hc : 0 < c.val) :
    Fixed A b (δ * c.val) (shortenPath (A := A) x c) := by
  apply (fixed_iff (mul_pos hδ hc)).mpr
  intro t
  change x (rescale c t) = _
  refine ((fixed_iff hδ).mp hx (rescale c t)).trans ?_
  apply congrArg₂ (fun u v : A.B.X => u + v)
  · change A.S (δ * (c.val * t.val)) (A.lift b) =
      A.S (δ * c.val * t.val) (A.lift b)
    rw [mul_assoc]
  · apply intervalIntegral.integral_congr
    intro z hz
    change A.toHeatKernel.integrand δ x x (rescale c t) z =
      A.toHeatKernel.integrand (δ * c.val) (shortenPath (A := A) x c)
        (shortenPath (A := A) x c) t z
    unfold integrand block
    rw [scale_earlier c t hz]
    have he : δ * (rescale c t).val * z^4 = δ * c.val * t.val * z^4 := by
      change δ * (c.val * t.val) * z^4 = _
      rw [mul_assoc δ c.val t.val]
    rw [he]
    rfl

/-- Keep the subtraction and the op-norm calculation on a single space.
Only the final application specializes the argument to the window. -/
private theorem quadratic_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] E) (a x y : E)
    (hx : x = a + Q x x) (hy : y = a + Q y y)
    (small : ‖Q‖ * (‖x‖ + ‖y‖) < 1) : x = y := by
  have diff : x - y = Q (x-y) x + Q y (x-y) := by
    refine (congrArg₂ (fun u v : E => u - v) hx hy).trans ?_
    simp only [map_sub, sub_apply]
    abel
  have est : ‖x-y‖ ≤ ‖Q‖ * (‖x‖ + ‖y‖) * ‖x-y‖ := by
    calc
      _ = ‖Q (x-y) x + Q y (x-y)‖ := congrArg norm diff
      _ ≤ ‖Q (x-y) x‖ + ‖Q y (x-y)‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖x-y‖ * ‖x‖ + ‖Q‖ * ‖y‖ * ‖x-y‖ :=
        add_le_add (Q.le_of_opNorm₂_le_of_le (x := x-y) (y := x) le_rfl le_rfl le_rfl)
          (Q.le_of_opNorm₂_le_of_le (x := y) (y := x-y) le_rfl le_rfl le_rfl)
      _ = _ := by ring
  by_contra hne
  have hlt : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have e := mul_lt_mul_of_pos_right small hlt
  rw [one_mul] at e
  exact (not_lt_of_ge est) e

theorem Fixed.short_unique {A : Heat i ν} {b : SpaceField i} {h : ℝ} {x y : Traj A}
    (hx : Fixed A b h x) (hy : Fixed A b h y)
    (small : ‖A.toHeatKernel.Q h‖ * (‖x‖ + ‖y‖) < 1) : x = y :=
  quadratic_unique (E := A.toHeatKernel.space.X) (A.toHeatKernel.Q h)
    (A.free h b) x y hx hy small

def clock (s δ t : ℝ) : UnitTime := Set.projIcc 0 1 zero_le_one ((t-s)/δ)

theorem clock_val {s δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc s (s+δ)) :
    (clock s δ t).val = (t-s)/δ := by
  have hm : (t-s)/δ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hδ.le, (div_le_one hδ).mpr (by linarith [ht.2])⟩
  unfold clock
  rw [Set.projIcc_of_mem _ hm]

theorem clock_eval (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : UnitTime) :
    clock s δ (s + δ*t.val) = t := by
  apply Subtype.ext
  have hle := mul_le_of_le_one_right hδ.le t.property.2
  rw [clock_val hδ ⟨le_add_of_nonneg_right (mul_nonneg hδ.le t.property.1), by linarith⟩]
  exact (div_eq_iff hδ.ne').mpr (by ring)

private theorem clock_scale (s : ℝ) {h δ t : ℝ} (hh : 0 < h) (hd : 0 < δ)
    (hle : h ≤ δ) (ht : t ∈ Icc s (s+h)) :
    rescale ⟨h/δ, div_nonneg hh.le hd.le, (div_le_one hd).mpr hle⟩ (clock s h t) =
      clock s δ t := by
  apply Subtype.ext
  change h/δ * (clock s h t).val = (clock s δ t).val
  rw [clock_val hh ht, clock_val hd ⟨ht.1, ht.2.trans (by linarith)⟩]
  field_simp

/-- Two arbitrary positive fixed windows with one seed coincide on a
nonempty closed prefix. No identification of their lifetimes is needed. -/
theorem Fixed.overlap {A : Heat i ν} {b : SpaceField i} {δ ε : ℝ} {x y : Traj A}
    (hx : Fixed A b δ x) (hy : Fixed A b ε y) (hd : 0 < δ) (he : 0 < ε) (s : ℝ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ δ ∧ h ≤ ε ∧
      ∀ t ∈ Icc s (s+h), x (clock s δ t) = y (clock s ε t) := by
  let H := A.toHeatKernel
  let M := ‖x‖ + ‖y‖
  let C := H.K * M ^ 4
  have hn : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ C := mul_nonneg H.K_pos.le (pow_nonneg hn 4)
  let h := min (min δ ε) (1 / (1 + C))
  have hh : 0 < h := lt_min (lt_min hd he) (by positivity)
  have hδ : h ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε : h ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  let c : UnitTime := ⟨h/δ, div_nonneg hh.le hd.le, (div_le_one hd).mpr hδ⟩
  let d : UnitTime := ⟨h/ε, div_nonneg hh.le he.le, (div_le_one he).mpr hε⟩
  have ex := hx.restrict hd c (div_pos hh hd)
  have ey := hy.restrict he d (div_pos hh he)
  rw [show δ * c.val = h by change δ * (h/δ) = h; field_simp] at ex
  rw [show ε * d.val = h by change ε * (h/ε) = h; field_simp] at ey
  have hs : ‖H.Q h‖ * M < 1 := by
    have hp : (‖H.Q h‖ * M) ^ 4 < 1 := by
      rw [mul_pow]
      calc
        _ ≤ H.K*h * M^4 := mul_le_mul_of_nonneg_right (H.response h hh) (by positivity)
        _ = h * C := by unfold C; ring
        _ < h * (1 + C) := mul_lt_mul_of_pos_left (by linarith) hh
        _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 1 + C)).mp (min_le_right _ _)
    by_contra hbad
    have hge := pow_le_pow_left₀ zero_le_one (le_of_not_gt hbad) 4
    rw [one_pow] at hge
    exact (not_lt_of_ge hge) hp
  have small : ‖A.toHeatKernel.Q h‖ *
      (‖shortenPath (A := A) x c‖ + ‖shortenPath (A := A) y d‖) < 1 := by
    refine lt_of_le_of_lt ?_ hs
    exact mul_le_mul_of_nonneg_left (add_le_add (shortenPath_bound (A := A) x c)
      (shortenPath_bound (A := A) y d)) (norm_nonneg (A.toHeatKernel.Q h))
  have same := ex.short_unique ey small
  refine ⟨h, hh, hδ, hε, ?_⟩
  intro t ht
  have e := congrArg (fun u : Traj A => u (clock s h t)) same
  change x (rescale c (clock s h t)) = y (rescale d (clock s h t)) at e
  rw [clock_scale s hh hd hδ ht, clock_scale s hh he hε ht] at e
  exact e

end MMSMPhysical.LocalNative
end
