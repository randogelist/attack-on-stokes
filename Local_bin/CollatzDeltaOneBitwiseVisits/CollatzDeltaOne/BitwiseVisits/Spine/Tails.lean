import Mathlib

/-! BitwiseVisits §4. Use the same variance budget for both tails.
S denotes σ². The weighted Cauchy estimate is an explicit hypothesis. -/
namespace CollatzDeltaOne.BitwiseVisits.Tails
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Compared to the single-tail denominator, the improvement is a square. -/
theorem improvement {S C g h : ℝ} (hs : 0 < S) (hv : 0 < S*C - h^2) :
    (g-h)^2 * C / (S*C-h^2) - (g^2 / S - C) =
      (g*h - S*C)^2 / (S * (S*C-h^2)) := by
  field_simp [hs.ne',hv.ne'] <;> ring

theorem single_le_joint {S C g h : ℝ} (hs : 0 < S) (hv : 0 < S*C - h^2) :
    g^2 / S - C ≤ (g-h)^2 * C / (S*C-h^2) := by
  apply sub_nonneg.mp
  rw [improvement hs hv]
  exact div_nonneg (sq_nonneg _) (mul_pos hs hv).le

/-- If the two lower bounds can be tested simultaneously, the mass Z
on the intermediate segment must pay the joint denominator. -/
theorem joint {S C g h Z : ℝ}
    (hs : 0 < S) (hc : 0 < C) (hg : h < g)
    (hv : 0 < S*C - h^2) (horder : S*C ≤ g*h)
    (cs : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (a*g + (b-a)*h)^2 ≤ S * (a^2 * Z + b^2 * C)) :
    (g-h)^2 * C / (S*C-h^2) ≤ Z := by
  let V := S*C - h^2
  let d := g-h
  have hd : 0 < d := sub_pos.mpr hg
  have hv' : 0 < V := hv
  let a := V / (C*d)
  let b := h/C
  have ha : 0 < a := div_pos hv' (mul_pos hc hd)
  have ho : a ≤ b := by
    apply (div_le_div_iff₀ (mul_pos hc hd) hc).mpr
    have hu : V ≤ h*d := by unfold V d; linarith only [horder]
    exact (mul_le_mul_of_nonneg_right hu hc.le).trans_eq (by ring)
  have he : a*g + (b-a)*h = S := by
    rw [show a*g + (b-a)*h = a*d + b*h by unfold d; ring]
    unfold a b
    field_simp [hd.ne',hc.ne'] <;> unfold V <;> ring
  have hpay : a^2 * (d^2 * C / V) + b^2 * C = S := by
    unfold a b
    field_simp [hc.ne',hd.ne',hv'.ne'] <;> unfold V <;> ring
  have hh := cs a b ha.le ho
  rw [he, pow_two S] at hh
  have hbound := le_of_mul_le_mul_left hh hs
  rw [← hpay] at hbound
  exact le_of_mul_le_mul_left (le_of_add_le_add_right hbound) (pow_pos ha 2)

/-- The weighted Cauchy inequality forces the proposed tail width. -/
theorem width {S C g h Z t w : ℝ}
    (hs : 0 < S) (hc : 0 < C) (hg : h < g) (ht : 0 < t)
    (hv : 0 < S*C - h^2) (horder : S*C ≤ g*h) (hw : 0 < w)
    (cs : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (a*g + (b-a)*h)^2 ≤ S * (a^2 * Z + b^2 * C))
    (hz : Z < t * (1/w - 1)) :
    w < t * (S*C-h^2) / (t * (S*C-h^2) + (g-h)^2*C) := by
  have hd := (joint hs hc hg hv horder cs).trans_lt hz
  have hm := (div_lt_iff₀ hv).mp hd
  have hx := mul_lt_mul_of_pos_right hm hw
  have hy : t * (1/w - 1) * (S*C-h^2) * w =
      t * (S*C-h^2) - t * (S*C-h^2) * w := by
    field_simp [hw.ne'] <;> ring
  rw [hy] at hx
  apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos ht hv)
    (mul_nonneg (sq_nonneg _) hc.le))).mpr
  linarith only [hx]

end CollatzDeltaOne.BitwiseVisits.Tails
