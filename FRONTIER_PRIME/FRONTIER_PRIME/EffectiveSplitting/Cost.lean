import FRONTIER_PRIME.Spine.Kummer

/-! A uniform bound for the splitting error in terms of the base window. -/

set_option autoImplicit false

namespace FrontierPrime.ES

theorem error_cost {x v L H A C n D δ : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hl : 4 ≤ L) (hh : 0 ≤ H) (ha : 0 ≤ A) (hc : 0 ≤ C) (hn : 0 ≤ n)
    (hd : 0 ≤ D) (hδ : 0 ≤ δ) (hV : v ≤ 6 * x * L) (hH : H ≤ 4 * L)
    (hD : D ≤ (2 * L) ^ 2 * n) (hΔ : δ ≤ A * D * (4 * L)) :
    C * Real.sqrt v * H * (δ + D * H) ≤
      (192 * C * (A + 1)) * Real.sqrt x * L ^ 5 * n := by
  have hL : 0 ≤ L := by linarith
  have hs : Real.sqrt v ≤ 3 * Real.sqrt x * L := by
    have hbase : 6 * L ≤ 9 * L ^ 2 := by nlinarith [sq_nonneg (L - 4)]
    have hsquare : (Real.sqrt v) ^ 2 ≤ (3 * Real.sqrt x * L) ^ 2 := by
      rw [Real.sq_sqrt hv, mul_pow, mul_pow, Real.sq_sqrt hx]
      calc
        v ≤ 6 * x * L := hV
        _ = x * (6 * L) := by ring
        _ ≤ x * (9 * L ^ 2) := mul_le_mul_of_nonneg_left hbase hx
        _ = _ := by ring
    have hr := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_sq (Real.sqrt_nonneg v),
      Real.sqrt_sq (show 0 ≤ 3 * Real.sqrt x * L by positivity)] at hr
    exact hr
  have hsum : δ + D * H ≤ (A + 1) * (4 * L) * ((2 * L) ^ 2 * n) := by
    calc
      _ ≤ A * D * (4 * L) + D * (4 * L) :=
        add_le_add hΔ (mul_le_mul_of_nonneg_left hH hd)
      _ = (A + 1) * (4 * L) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  calc
    _ ≤ C * (3 * Real.sqrt x * L) * H * (δ + D * H) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) hh)
        (add_nonneg hδ (mul_nonneg hd hh))
    _ ≤ C * (3 * Real.sqrt x * L) * H * ((A + 1) * (4 * L) * ((2 * L) ^ 2 * n)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ C * (3 * Real.sqrt x * L) * (4 * L) *
        ((A + 1) * (4 * L) * ((2 * L) ^ 2 * n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by positivity)) (by positivity)
    _ = _ := by ring

end FrontierPrime.ES
