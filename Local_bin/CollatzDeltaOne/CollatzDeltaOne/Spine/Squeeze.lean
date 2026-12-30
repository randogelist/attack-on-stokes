import Mathlib

/-! A Tauberian estimate on one geometric interval at a time. The step
can depend on the requested precision. -/
namespace CollatzDeltaOne.Squeeze
open Filter Topology Real
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem shift (h : ℝ) : Tendsto (fun x : ℝ => x - h) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b + h)] with x hx
  linarith

private theorem contract {f : ℝ → ℝ} {M h r u : ℝ}
    (hr : 0 ≤ r) (hb : ∀ x, f x ≤ M) (hu : 0 ≤ u)
    (hs : ∀ᶠ x in atTop, f x ≤ r * f (x - h) + (1 - r) * u)
    (k : ℕ) : ∀ᶠ x in atTop, f x ≤ r^k * M + u := by
  induction k with
  | zero =>
    refine Eventually.of_forall ?_
    intro x
    rw [pow_zero, one_mul]
    exact (hb x).trans (le_add_of_nonneg_right hu)
  | succ k ih =>
    filter_upwards [hs, (shift h).eventually ih] with x hx ht
    calc
      _ ≤ r * f (x - h) + (1 - r) * u := hx
      _ ≤ r * (r^k * M + u) + (1 - r) * u :=
        add_le_add (mul_le_mul_of_nonneg_left ht hr) le_rfl
      _ = _ := by rw [pow_succ]; ring

private theorem incremental {h d y z ε : ℝ} (hd : 0 ≤ d)
    (hh : 0 < h) (hs : d * h ≤ ε/4)
    (hl : exp (-h) * y ≤ z) (hu : z ≤ y)
    (hc : |y - d*h| ≤ (1 - exp (-h)) * (ε/4)) :
    |z - (1 - exp (-h))*d| ≤ (1 - exp (-h)) * (ε/2) := by
  let r := exp (-h)
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)
  have h₁ : 1 - r ≤ h := by
    dsimp [r]
    linarith only [Real.add_one_le_exp (-h)]
  have h₂ : h*r ≤ 1 - r := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) hr.le
    have e : exp h * r = 1 := by
      dsimp [r]
      rw [← exp_add, add_neg_cancel, exp_zero]
    linarith only [this,e]
  have hstep := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr')
  have hlo := mul_le_mul_of_nonneg_left h₁ hd
  have hhi := mul_le_mul_of_nonneg_left h₂ hd
  have hz : -((1-r) * (ε/4)) ≤ y - d*h ∧ y - d*h ≤ (1-r) * (ε/4) :=
    abs_le.mp hc
  have hdown := mul_le_mul_of_nonneg_left hz.1 hr.le
  have hsign : 0 ≤ (1-r)*(ε/4) := (abs_nonneg _).trans hc
  have hshrink := mul_le_of_le_one_left hsign hr'
  change |z - (1-r) * d| ≤ (1-r) * (ε/2)
  change r * y ≤ z at hl
  apply abs_le.mpr
  constructor
  · linarith only [hl,hdown,hshrink,hlo,hstep]
  · linarith only [hu,hz.2,hhi,hstep]

def SmallIncrements (H : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
    Tendsto (fun x => H x - H (x-h) - d*h) atTop (𝓝 0)

theorem density {F H : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hw : ∀ x h : ℝ, 0 < h →
      exp (-h) * (H x - H (x-h)) ≤ F x - exp (-h)*F (x-h) ∧
      F x - exp (-h)*F (x-h) ≤ H x - H (x-h))
    (hs : SmallIncrements H d) : Tendsto F atTop (𝓝 d) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨h,hh,ht,hi⟩ := hs (ε/4/(d+1)) (by positivity)
  have hd' : d*h ≤ ε/4 := by
    have := (lt_div_iff₀ (by linarith : 0 < d+1)).mp ht
    linarith
  let r := exp (-h)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hi' := Metric.tendsto_nhds.mp hi ((1-r)*(ε/4))
    (mul_pos (sub_pos.mpr hr') (by positivity))
  let f := fun x => |F x - d|
  have hf (x : ℝ) : f x ≤ 1 + d := by
    obtain ⟨hx,hx'⟩ := hb x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : ∀ᶠ x in atTop, f x ≤ r * f (x-h) + (1-r)*(ε/2) := by
    filter_upwards [hi'] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    obtain ⟨hl,hu⟩ := hw x h hh
    have hstep := incremental (ε := ε) hd hh hd' hl hu hx.le
    have heq : F x - d = r * (F (x-h) - d) +
        (F x - r * F (x-h) - (1-r)*d) := by ring
    dsimp only [f]
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hr]
    exact add_le_add le_rfl hstep
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const (1+d)
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds
    (show (0:ℝ)*(1+d) < ε/2 by linarith))).exists
  change r^k * (1+d) < ε/2 at hk
  filter_upwards [contract (h := h) hr.le hf (half_pos he).le hc k] with x hx
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hx (by linarith only [hk])

end CollatzDeltaOne.Squeeze
