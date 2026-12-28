import GL2FixedGap.Spine.Defs

/-! Interpretation of the three exact tests for a concave quadratic. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement

def Under (m P B K l u : ℝ) : Prop :=
  ∀ p : ℝ, l ≤ p → p ≤ u → P + B*p - K*p^2 ≤ m

theorem under_vertex {m P B K l u : ℝ} (hk : 0 < K)
    (h : 0 < 4*K*(m-P) - B^2) : Under m P B K l u := by
  intro p _ _
  have e : 0 < 4*K*(m-(P+B*p-K*p^2)) := by
    linarith only [h, sq_nonneg (2*K*p-B)]
  exact (sub_pos.mp (pos_of_mul_pos_right e (by positivity))).le

theorem under_left {m P B K l u : ℝ} (hk : 0 < K)
    (hs : 0 < 2*K*l - B) (h : 0 < m-P-B*l+K*l^2) : Under m P B K l u := by
  intro p hl _
  linarith only [h, mul_nonneg hs.le (sub_nonneg.mpr hl), mul_nonneg hk.le (sq_nonneg (p-l))]

theorem under_right {m P B K l u : ℝ} (hk : 0 < K)
    (hs : 0 < B - 2*K*u) (h : 0 < m-P-B*u+K*u^2) : Under m P B K l u := by
  intro p _ hu
  linarith only [h, mul_nonneg hs.le (sub_nonneg.mpr hu), mul_nonneg hk.le (sq_nonneg (p-u))]

theorem total_bound {t K : ℝ} {P B : ℝ → ℝ} (ht : 0 ≤ t)
    (cap : ∀ a : ℝ, 0 ≤ a → Under 1000000 (P a) (B a) K 0 (a^2))
    (small : ∀ a : ℝ, 0 ≤ a → a ≤ t^2/2 → Under 0 (P a) (B a) K 0 (a^2))
    (strip : ∀ a : ℝ, t^2/2 ≤ a → Under 0 (P a) (B a) K ((a-t^2/2)^2) (a^2))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P (avg x y) + B (avg x y) * prod x y - K * prod x y ^ 2 ≤
      1000000 * totalHit t x y := by
  have ha : 0 ≤ avg x y := div_nonneg (add_nonneg hx hy) (by norm_num)
  have hp : 0 ≤ prod x y := mul_nonneg hx hy
  have hu : prod x y ≤ avg x y ^ 2 := by
    apply sub_nonneg.mp
    change 0 ≤ gap x y
    rw [gap_identity]
    positivity
  by_cases hit : t < |Real.sqrt x - Real.sqrt y|
  · rw [totalHit, if_pos hit, mul_one]
    exact cap _ ha _ hp hu
  · rw [totalHit, if_neg hit, mul_zero]
    rcases le_total (avg x y) (t^2/2) with hle | hge
    · exact small _ ha hle _ hp hu
    refine strip (avg x y) hge (prod x y) ?_ hu
    have hh := pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hit) 2
    rw [sq_abs] at hh
    have le : avg x y - t^2/2 ≤ Real.sqrt x * Real.sqrt y := by
      unfold avg
      linarith only [hh, Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hge) le 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy, prod])

end GL2FixedGap
end
