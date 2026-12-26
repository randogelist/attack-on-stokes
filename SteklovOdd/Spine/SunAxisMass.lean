import Spine.SunArcTransfer

/-! A strictly ordered axial profile identifies both occupied windows.
Calculations use open subintervals so the threshold points are harmless. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sun_axis_slice {D f : ℝ → ℝ} {l r c : ℝ}
    (hl : -Real.pi ≤ l) (hr : r ≤ Real.pi) (hlr : l ≤ r)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (-Real.pi) Real.pi), x ∈ Ioo l r → D x = c) :
    (∫ x in l..r, D x * f x) = c * (∫ x in l..r, f x) := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le hlr, ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  have hh := (ae_restrict_iff' measurableSet_Ioo).mp h
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := r)),
    ae_restrict_of_ae hh] with x hx hd
  rw [hd ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩ hx]

private theorem sun_axis_levels {u : ℝ → ℝ} {a b τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b < Real.pi) (hτ : 0 < τ)
    (hanti : StrictAntiOn u (Icc (0:ℝ) Real.pi)) (hl : u a = τ)
    (hr : u (Real.pi-b) = -τ) {x : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) :
    (|x| < a ∨ Real.pi-b < |x| → τ^2 < u |x| ^ 2) ∧
    (a < |x| → |x| < Real.pi-b → u |x| ^ 2 < τ^2) := by
  have hX : |x| ∈ Icc (0:ℝ) Real.pi := ⟨abs_nonneg _, (abs_lt.mpr ⟨hx.1, hx.2⟩).le⟩
  have hA : a ∈ Icc (0:ℝ) Real.pi := ⟨ha.le, by linarith⟩
  have hB : Real.pi-b ∈ Icc (0:ℝ) Real.pi := ⟨by linarith, by linarith⟩
  constructor
  · intro h
    rw [← sq_abs (u |x|)]
    apply (sq_lt_sq₀ hτ.le (abs_nonneg (u |x|))).mpr
    rcases h with h | h
    · exact (hl.ge.trans_lt (hanti hX hA h)).trans_le (le_abs_self _)
    · have hlt : u |x| < -τ := (hanti hB hX h).trans_eq hr
      exact (show τ < -(u |x|) by linarith only [hlt]).trans_le (neg_le_abs _)
  · intro h₁ h₂
    have hu : u |x| < τ := (hanti hA hX h₁).trans_eq hl
    have hd : -τ < u |x| := hr.ge.trans_lt (hanti hX hB h₂)
    have h := (sq_lt_sq₀ (abs_nonneg (u |x|)) hτ.le).mpr (abs_lt.mpr ⟨hd, hu⟩)
    rwa [sq_abs] at h

theorem sun_axis_moments {E : Set ℝ} (hs : E ⊆ Set.Ico (0:ℝ) (2*Real.pi))
    (hm : MeasurableSet E) {u : ℝ → ℝ} {a b β τ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b < Real.pi) (hτ : 0 < τ)
    (hanti : StrictAntiOn u (Set.Icc (0:ℝ) Real.pi)) (hl : u a = τ)
    (hr : u (Real.pi-b) = -τ)
    (hcut : ∀ᵐ x ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
      (τ^2 < u |x| ^ 2 → diskDensity E (x+β) = 1) ∧
      (u |x| ^ 2 < τ^2 → diskDensity E (x+β) = 0)) :
    SunArcMoments E a b β := by
  intro f hc hp
  let D (x : ℝ) := diskDensity E (x+β)
  let g (x : ℝ) := f (x+β)
  let w (x : ℝ) := diskDensity E x * f x
  let G (x : ℝ) := D x * g x
  have hw : Function.Periodic w (2*Real.pi) := (diskDensity_periodic E).mul hp
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  have hg' : Function.Periodic g (2*Real.pi) := by
    intro x
    unfold g
    rw [add_right_comm, hp (x+β)]
  have hi (l r : ℝ) : IntervalIntegrable G volume l r := by
    have hi' : IntervalIntegrable w volume (l+β) (r+β) :=
      diskDensity_mul_integrable hm hc _ _
    have ht := hi'.comp_add_right β
    rw [add_sub_cancel_right, add_sub_cancel_right] at ht
    exact ht
  have hfull : (∫ x in E, f x) = ∫ x in -Real.pi..Real.pi, G x := by
    rw [← diskDensity_mul_integral hs hm f]
    change (∫ x in (0:ℝ)..2*Real.pi, w x) = ∫ x in -Real.pi..Real.pi, w (x+β)
    rw [intervalIntegral.integral_comp_add_right w,
      show Real.pi+β = -Real.pi+β + 2*Real.pi by ring,
      hw.intervalIntegral_add_eq (-Real.pi+β) 0, zero_add]
  have block (l r c : ℝ) (hl' : -Real.pi ≤ l) (hr' : r ≤ Real.pi) (hlr : l ≤ r)
      (hslice : ∀ x ∈ Ioo l r, (|x| < a ∨ Real.pi-b < |x|) ∧ c = 1 ∨
        (a < |x| ∧ |x| < Real.pi-b) ∧ c = 0) :
      (∫ x in l..r, G x) = c * (∫ x in l..r, g x) := by
    apply sun_axis_slice (D := D) (f := g) hl' hr' hlr
    filter_upwards [hcut] with x hχ
    intro hx
    have hlev := sun_axis_levels ha hb hsum hτ hanti hl hr
      (x := x) ⟨hl'.trans_lt hx.1, hx.2.trans_le hr'⟩
    rcases hslice x hx with ⟨h, rfl⟩ | ⟨⟨h₁,h₂⟩, rfl⟩
    · exact hχ.1 (hlev.1 h)
    · exact hχ.2 (hlev.2 h₁ h₂)
  have h₁ := block (-Real.pi) (-Real.pi+b) 1 le_rfl (by linarith) (by linarith)
    (fun x hx => Or.inl ⟨Or.inr (by linarith only [hx.2, neg_le_abs x]), rfl⟩)
  have h₂ := block (-Real.pi+b) (-a) 0 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inr ⟨⟨by linarith only [hx.2, neg_le_abs x],
      abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩, rfl⟩)
  have h₃ := block (-a) a 1 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inl ⟨Or.inl (abs_lt.mpr ⟨hx.1, hx.2⟩), rfl⟩)
  have h₄ := block a (Real.pi-b) 0 (by linarith) (by linarith) (by linarith)
    (fun x hx => Or.inr ⟨⟨hx.1.trans_le (le_abs_self x),
      abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩⟩, rfl⟩)
  have h₅ := block (Real.pi-b) Real.pi 1 (by linarith) le_rfl (by linarith)
    (fun x hx => Or.inl ⟨Or.inr (hx.1.trans_le (le_abs_self x)), rfl⟩)
  have hw₁ : (∫ x in -Real.pi..(-Real.pi+b), g x) =
      ∫ x in Real.pi..Real.pi+b, g x := by
    have h := intervalIntegral.integral_comp_add_right
      (a := -Real.pi) (b := -Real.pi+b) g (2*Real.pi)
    have hg'' (x : ℝ) : g (x + 2*Real.pi) = g x := hg' x
    simp only [hg''] at h
    rwa [show -Real.pi + 2*Real.pi = Real.pi by ring,
      show -Real.pi + b + 2*Real.pi = Real.pi+b by ring] at h
  change (∫ x in E, f x) = (∫ x in -a..a, g x) + ∫ x in Real.pi-b..Real.pi+b, g x
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
        (hi (-Real.pi) (-Real.pi+b)) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi+b) (-a)) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-a) a) (hi _ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hi a (Real.pi-b)) (hi _ Real.pi),
      h₁, h₂, h₃, h₄, h₅, hw₁,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (Real.pi-b) Real.pi) (hg.intervalIntegrable _ (Real.pi+b))]
  ring

#print axioms sun_axis_moments

end SteklovOdd
