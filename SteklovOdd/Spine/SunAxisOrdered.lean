import Spine.SunAxisLevels

/-! Fix the orientation with the wider positive window, allowing equality.
The half-turn in the second case also reverses the sign of the trace. -/

namespace SteklovOdd

open Set Filter MeasureTheory

structure SunAxisArcs (E : Set ℝ) (a b β τ : ℝ) (g : ℝ → ℝ) : Prop where
  order : b ≤ a
  width : 0 < b
  separated : a+b < Real.pi
  threshold : 0 < τ
  continuous : Continuous g
  periodic : Function.Periodic g (2*Real.pi)
  axis : ∀ x : ℝ, g (-x+β) = g (x+β)
  monotone : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi)
  left : g (a+β) = τ
  right : g (Real.pi-b+β) = -τ
  moments : SunArcMoments E a b β
  mean : (∫ x in (0:ℝ)..a, g (x+β)) + (∫ x in Real.pi-b..Real.pi, g (x+β)) = 0

private theorem sun_axis_flip {g : ℝ → ℝ} {β : ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β)) (x : ℝ) :
    g (2*Real.pi-x+β) = g (x+β) := by
  rw [show 2*Real.pi-x+β = (-x+β)+2*Real.pi by ring, hp (-x+β), haxis]

theorem sun_axis_mean {E : Set ℝ} {g : ℝ → ℝ} {a b β : ℝ}
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hmean : (∫ x in E, g x) = 0) (hm : SunArcMoments E a b β) :
    (∫ x in (0:ℝ)..a, g (x+β)) + (∫ x in Real.pi-b..Real.pi, g (x+β)) = 0 := by
  let G (x : ℝ) := g (x+β)
  have hc : Continuous G := hg.comp (continuous_id.add continuous_const)
  have h₁ : (∫ x in -a..0, G x) = ∫ x in (0:ℝ)..a, G x := by
    have he (x : ℝ) : G (-x) = G x := haxis x
    have h := intervalIntegral.integral_comp_neg G (a := 0) (b := a)
    simp only [he, neg_zero] at h
    exact h.symm
  have h₂ : (∫ x in Real.pi..Real.pi+b, G x) = ∫ x in Real.pi-b..Real.pi, G x := by
    have he (x : ℝ) : G (2*Real.pi-x) = G x := sun_axis_flip hp haxis x
    have h := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := Real.pi+b)
      G (2*Real.pi)
    simp only [he] at h
    rwa [show 2*Real.pi-(Real.pi+b) = Real.pi-b by ring,
      show 2*Real.pi-Real.pi = Real.pi by ring] at h
  have h : (∫ x in E, g x) = (∫ x in -a..a, G x) + ∫ x in Real.pi-b..Real.pi+b, G x :=
    hm g hg hp
  rw [hmean, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (Real.pi-b) Real.pi) (hc.intervalIntegrable Real.pi (Real.pi+b)),
    h₁, h₂] at h
  change (∫ x in (0:ℝ)..a, G x) + (∫ x in Real.pi-b..Real.pi, G x) = 0
  linarith only [h]

private theorem sun_axis_arcs {E : Set ℝ} {a b β τ : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (τ ^ 2 < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < τ ^ 2 → x ∉ E))
    (hba : b ≤ a) (hb : 0 < b) (hab : a+b < Real.pi) (ht : 0 < τ)
    (hl : g (a+β) = τ) (hr : g (Real.pi-b+β) = -τ) :
    SunAxisArcs E a b β τ g := by
  have hu : ∀ x ∈ Ioo (-Real.pi) Real.pi, g (x+β) = g (|x|+β) := by
    intro x _
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      exact (haxis x).symm
  have hm := sun_axis_moments hs he (hb.trans_le hba) hb hab ht hanti hl hr
    (sun_axis_cut (u := fun x => g (x+β)) hp hu hcut)
  exact ⟨hba, hb, hab, ht, hg, hp, haxis, hanti, hl, hr, hm,
    sun_axis_mean hg hp haxis hmean hm⟩

theorem sun_axis_ordered {E : Set ℝ} {α β q : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (hα : α ∈ Ioo (0:ℝ) 1)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0) (hunit : (∫ x in E, g x ^ 2) = 1)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E)) :
    0 < q ∧ ∃ a b γ s : ℝ, s ^ 2 = 1 ∧ SunAxisArcs E a b γ (Real.sqrt q) (fun x => s*g x) := by
  obtain ⟨hq, a, b, ha, hb, hab, hl, hr⟩ :=
    sun_axis_endpoints hs he hv hα hg hp haxis hanti hmean hunit hcut
  have ht := Real.sqrt_pos.2 hq
  refine ⟨hq, ?_⟩
  rcases le_total b a with hba | hba
  · refine ⟨a, b, β, 1, one_pow _, ?_⟩
    simp only [one_mul]
    exact sun_axis_arcs hs he hg hp haxis hanti hmean
      (by rwa [Real.sq_sqrt hq.le]) hba hb hab ht hl hr
  · let γ := Real.pi+β
    have hflip (x : ℝ) : g (x+γ) = g (Real.pi-x+β) := by
      rw [show x+γ = 2*Real.pi-(Real.pi-x)+β by unfold γ; ring]
      exact sun_axis_flip hp haxis (Real.pi-x)
    have haxis' (x : ℝ) : -g (-x+γ) = -g (x+γ) := by
      rw [hflip x, show -x+γ = Real.pi-x+β by unfold γ; ring]
    have hanti' : StrictAntiOn (fun x => -g (x+γ)) (Icc (0:ℝ) Real.pi) := by
      intro x hx y hy hxy
      have hR (t : ℝ) (ht' : t ∈ Icc (0:ℝ) Real.pi) : Real.pi-t ∈ Icc (0:ℝ) Real.pi :=
        ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
      change -g (y+γ) < -g (x+γ)
      rw [hflip x, hflip y]
      exact neg_lt_neg (hanti (hR y hy) (hR x hx) (sub_lt_sub_left hxy _))
    refine ⟨b, a, γ, -1, by norm_num, ?_⟩
    simp only [neg_one_mul]
    refine sun_axis_arcs (g := fun x => -g x) hs he hg.neg (fun x => congrArg Neg.neg (hp x))
      haxis' hanti' (by rw [integral_neg, hmean, neg_zero])
      (by simpa only [Real.sq_sqrt hq.le, neg_sq] using hcut)
      hba ha (by linarith only [hab]) ht ?_ ?_
    · rw [hflip b, hr, neg_neg]
    · rw [hflip (Real.pi-a), sub_sub_cancel, hl]

#print axioms sun_axis_mean
#print axioms sun_axis_ordered

end SteklovOdd
