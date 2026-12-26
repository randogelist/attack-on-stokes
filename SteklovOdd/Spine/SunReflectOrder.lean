import Spine.SunKernel
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-! A nonconstant periodic profile with a strict reflection alternative
is even about a maximum and strictly decreases on the next half-turn. -/

namespace SteklovOdd

open Set

def SunReflectionOrder (F : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+θ) < F (-x+θ)) ∨
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+θ) = F (-x+θ)) ∨
    (∀ x ∈ Ioo (0:ℝ) Real.pi, F (-x+θ) < F (x+θ))

private theorem sun_reflection_extend {F : ℝ → ℝ} (hp : Function.Periodic F (2*Real.pi))
    {β : ℝ} (he : ∀ x ∈ Ioo (0:ℝ) Real.pi, F (x+β) = F (-x+β))
    (x : ℝ) : F (-x+β) = F (x+β) := by
  let G (t : ℝ) := F (-t+β) - F (t+β)
  have hG : Function.Periodic G (2*Real.pi) := by
    intro t
    unfold G
    rw [show -(t+2*Real.pi)+β = (-t+β)-2*Real.pi by ring,
      show t+2*Real.pi+β = (t+β)+2*Real.pi by ring, hp.sub_eq, hp (t+β)]
  let t := toIcoMod Real.two_pi_pos (-Real.pi) x
  have ht : t ∈ Ico (-Real.pi) Real.pi := by
    simpa only [show -Real.pi+2*Real.pi = Real.pi by ring] using
      toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) x
  have h : G x = G t := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hG.zsmul (toIcoDiv Real.two_pi_pos (-Real.pi) x) (toIcoMod Real.two_pi_pos (-Real.pi) x)
  apply sub_eq_zero.mp
  change G x = 0
  rw [h]
  change F (-t+β) - F (t+β) = 0
  apply sub_eq_zero.mpr
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀, neg_neg, show Real.pi+β = (-Real.pi+β)+2*Real.pi by ring, hp _]
  rcases lt_trichotomy t 0 with hn | hz | hp'
  · simpa only [neg_neg] using he (-t) ⟨by linarith, by linarith⟩
  · rw [hz, neg_zero]
  · exact (he t ⟨hp', ht.2⟩).symm

private theorem sun_small_period_constant {F : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ r ∈ Ioo (0:ℝ) d, Function.Periodic F r) (a b : ℝ) : F a = F b := by
  have same (u v : ℝ) (huv : u < v) : F u = F v := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((v-u)/d)
    have hn' : 0 < (n : ℝ) := (div_pos (sub_pos.mpr huv) hd).trans hn
    have hr : (v-u)/(n:ℝ) ∈ Ioo (0:ℝ) d :=
      ⟨div_pos (sub_pos.mpr huv) hn', (div_lt_iff₀ hn').mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hn)⟩
    have H := (h _ hr).nat_mul n u
    rw [mul_div_cancel₀ _ hn'.ne', show u+(v-u) = v by ring] at H
    exact H.symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact same a b hab
  · rw [hab]
  · exact (same b a hab).symm

/-- A flat interval would give every sufficiently small period by composing
two nearby reflections. -/
private theorem sun_no_flat {F : ℝ → ℝ} (hp : Function.Periodic F (2*Real.pi))
    (hne : ∃ x y, F x ≠ F y) (ho : SunReflectionOrder F)
    {l r : ℝ} (hlr : l < r) (hw : r-l ≤ Real.pi)
    (hf : ∀ t ∈ Icc l r, F t = F l) : False := by
  have mirror (t : ℝ) (ht : t ∈ Ioc l r) (z : ℝ) : F (l+t-z) = F z := by
    let θ := (l+t)/2
    let u := (t-l)/2
    have hu : u ∈ Ioo (0:ℝ) Real.pi :=
      ⟨by unfold u; linarith only [ht.1], by unfold u; linarith only [ht.2, hw, Real.pi_pos]⟩
    have he : F (u+θ) = F (-u+θ) := by
      rw [show u+θ = t by unfold u θ; ring, show -u+θ = l by unfold u θ; ring]
      exact hf t ⟨ht.1.le, ht.2⟩
    rcases ho θ with h | h | h
    · exact False.elim ((h u hu).ne he)
    · have H := sun_reflection_extend hp h (z-θ)
      rw [show -(z-θ)+θ = l+t-z by unfold θ; ring, sub_add_cancel] at H
      exact H
    · exact False.elim ((h u hu).ne he.symm)
  obtain ⟨a,b,hab⟩ := hne
  apply hab
  apply sun_small_period_constant (sub_pos.mpr hlr)
  intro w hw'
  intro z
  rw [show z+w = l+r-(l+(r-w)-z) by ring, mirror r ⟨hlr, le_rfl⟩,
    mirror (r-w) ⟨by linarith only [hw'.2], by linarith only [hw'.1]⟩]

theorem sun_axis_of_order {F : ℝ → ℝ} (hc : Continuous F)
    (hp : Function.Periodic F (2*Real.pi)) (hne : ∃ x y, F x ≠ F y)
    (ho : SunReflectionOrder F) :
    ∃ β : ℝ, (∀ x, F (-x+β) = F (x+β)) ∧
      StrictAntiOn (fun x => F (x+β)) (Icc (0:ℝ) Real.pi) := by
  obtain ⟨β, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hc.continuousOn
  have peak (x : ℝ) : F x ≤ F β := by
    have he : F x = F (toIcoMod Real.two_pi_pos 0 x) := by
      simpa only [toIcoMod_add_toIcoDiv_zsmul] using
        hp.zsmul (toIcoDiv Real.two_pi_pos 0 x) (toIcoMod Real.two_pi_pos 0 x)
    have ht : toIcoMod Real.two_pi_pos 0 x ∈ Ico (0:ℝ) (2*Real.pi) := by
      simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    rw [he]
    exact hm (Ico_subset_Icc_self ht)
  have side (t : ℝ) (ht : t ∈ Ioo (0:ℝ) Real.pi) (x : ℝ)
      (hx : x ∈ Ioo (0:ℝ) Real.pi) :
      F (x+(β+t)) ≤ F (-x+(β+t)) ∧ F (-x+(β-t)) ≤ F (x+(β-t)) := by
    constructor
    · rcases ho (β+t) with h | h | h
      · exact (h x hx).le
      · exact (h x hx).le
      · have hb := h t ht
        rw [show -t+(β+t) = β by ring] at hb
        exact False.elim (hb.not_ge (peak _))
    · rcases ho (β-t) with h | h | h
      · have hb := h t ht
        rw [show t+(β-t) = β by ring] at hb
        exact False.elim (hb.not_ge (peak _))
      · exact (h x hx).ge
      · exact (h x hx).le
  refine ⟨β, sun_reflection_extend hp ?_, ?_⟩
  · intro x hx
    have H₁ : IsClosed {t : ℝ | F (x+(β+t)) ≤ F (-x+(β+t))} :=
      isClosed_le (hc.comp (continuous_const.add (continuous_const.add continuous_id)))
        (hc.comp (continuous_const.add (continuous_const.add continuous_id)))
    have H₂ : IsClosed {t : ℝ | F (-x+(β-t)) ≤ F (x+(β-t))} :=
      isClosed_le (hc.comp (continuous_const.add (continuous_const.sub continuous_id)))
        (hc.comp (continuous_const.add (continuous_const.sub continuous_id)))
    have hs : Ioo (0:ℝ) Real.pi ⊆ {t : ℝ | F (x+(β+t)) ≤ F (-x+(β+t))} ∩
        {t : ℝ | F (-x+(β-t)) ≤ F (x+(β-t))} := fun t ht => side t ht x hx
    have hzero : (0:ℝ) ∈ closure (Ioo (0:ℝ) Real.pi) := by
      rw [closure_Ioo Real.pi_pos.ne]
      exact ⟨le_rfl, Real.pi_pos.le⟩
    have h := closure_minimal hs (H₁.inter H₂) hzero
    simp only [mem_inter_iff, mem_setOf_eq, add_zero, sub_zero] at h
    exact le_antisymm h.1 h.2
  · have anti (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ Real.pi) (hxy : x ≤ y) :
        F (y+β) ≤ F (x+β) := by
      rcases hxy.eq_or_lt with h | h
      · rw [h]
      have h' := (side ((x+y)/2) ⟨by linarith, by linarith⟩
        ((y-x)/2) ⟨by linarith, by linarith [Real.pi_pos]⟩).1
      rwa [show (y-x)/2+(β+(x+y)/2) = y+β by ring,
        show -((y-x)/2)+(β+(x+y)/2) = x+β by ring] at h'
    intro x hx y hy hxy
    refine lt_of_le_of_ne (anti x y hx.1 hy.2 hxy.le) ?_
    intro he
    apply sun_no_flat hp hne ho (show x+β < y+β by linarith only [hxy])
      (by linarith only [hx.1, hy.2])
    intro t ht
    have h₁ := anti x (t-β) hx.1 (by linarith only [ht.2, hy.2]) (by linarith only [ht.1])
    have h₂ := anti (t-β) y (by linarith only [ht.1, hx.1]) hy.2 (by linarith only [ht.2])
    rw [sub_add_cancel] at h₁ h₂
    exact le_antisymm h₁ (he.ge.trans h₂)

#print axioms sun_axis_of_order

end SteklovOdd
