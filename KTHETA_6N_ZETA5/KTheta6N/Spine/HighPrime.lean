import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# High-prime local losses for the 6n determinant

The two selection polynomials include the gains from both alternants.
The last theorem identifies the resulting integer offset before the
factorial contribution. The pole valuations and class counts themselves
are separate from these arithmetic identities.
-/

namespace KTheta6N

/-- Two consecutive integers have nonnegative product. -/
theorem consecutiveProduct_nonneg (j : ℤ) : 0 ≤ j * (j - 1) := by
  by_cases hj : j ≤ 0
  · calc
      0 ≤ (-j) * (1 - j) := mul_nonneg (by omega) (by omega)
      _ = j * (j - 1) := by ring
  · exact mul_nonneg (by omega) (by omega)

/-- For s ≤ n, k counts high labels and (u,v) counts the selected high and low labels. -/
def protectedSelection (k u v : ℤ) : ℤ :=
  -(k + 1) * u + (4 - k) * v + (u + v) * (u + v - 1)

/-- For s > n, with the same count convention. -/
def unprotectedSelection (k u v : ℤ) : ℤ :=
  -(k + 6) * u - (k + 1) * v + (u + v) * (u + v - 1)

theorem protectedSelection_factor (k u v : ℤ) :
    protectedSelection k u v + 2 * k =
      (k - u - v) * (k - u - v - 1) + (3 - k) * (k - u) + (k + 2) * v := by
  unfold protectedSelection
  ring

theorem unprotectedSelection_factor (k u v : ℤ) :
    unprotectedSelection k u v + 7 * k =
      (v - (k - u)) * (v - (k - u) - 1) + (6 - k) * (k - u) + (k - 1) * v := by
  unfold unprotectedSelection
  ring

/-- The factorization only needs u ≤ k and v ≥ 0 among the selection constraints. -/
theorem protectedSelection_bound {k u v : ℤ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (hu : u ≤ k) (hv : 0 ≤ v) :
    -2 * k ≤ protectedSelection k u v := by
  have h : 0 ≤ protectedSelection k u v + 2 * k := by
    rw [protectedSelection_factor]
    exact add_nonneg
      (add_nonneg (consecutiveProduct_nonneg _)
        (mul_nonneg (by omega) (by omega))) (mul_nonneg (by omega) hv)
  omega

/-- The actual classes have k ≤ 4. The inequality holds through k = 6. -/
theorem unprotectedSelection_bound {k u v : ℤ} (hk : 1 ≤ k) (hk' : k ≤ 6)
    (hu : u ≤ k) (hv : 0 ≤ v) :
    -7 * k ≤ unprotectedSelection k u v := by
  have h : 0 ≤ unprotectedSelection k u v + 7 * k := by
    rw [unprotectedSelection_factor]
    exact add_nonneg
      (add_nonneg (consecutiveProduct_nonneg _)
        (mul_nonneg (by omega) (by omega))) (mul_nonneg (by omega) hv)
  omega

theorem protectedSelection_attains (k : ℤ) :
    protectedSelection k k 0 = -2 * k := by
  unfold protectedSelection
  ring

theorem unprotectedSelection_attains (k : ℤ) :
    unprotectedSelection k k 0 = -7 * k := by
  unfold unprotectedSelection
  ring

/-- In a two-label zero class the node difference has valuation two.
The frozen schedule uses the weaker lower bound −6. -/
theorem zeroPairSelection_bound {z : ℤ} (hz : 0 ≤ z) (hz' : z ≤ 2) :
    -3 ≤ -3 * z + 2 * z * (z - 1) := by
  have h : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

/-- Row loss κ. Subtractions are in ℤ. -/
def highCorner (n p : ℕ) : ℤ :=
  max 0 (9 * (n : ℤ) - 2 * (p : ℤ) + 2)

/-- H′ in the band 3n < p ≤ 8n. -/
def highLabelCount (n p : ℕ) : ℤ :=
  if p ≤ 4 * n then 8 * (n : ℤ) - (p : ℤ) - 1
  else 8 * (n : ℤ) - (p : ℤ)

/-- P′ in the band 3n < p ≤ 8n. -/
def highProtectedCount (n p : ℕ) : ℤ :=
  if p ≤ 4 * n then
    2 * (n : ℤ) + min (n : ℤ) (8 * (n : ℤ) - 2 * (p : ℤ))
  else if 3 * p ≤ 16 * n then
    (n : ℤ) + max 0 (9 * (n : ℤ) - 2 * (p : ℤ) + 1)
  else
    min (n : ℤ) (8 * (n : ℤ) - (p : ℤ))

/-- The original conservative zero-class loss in the band 3n < p ≤ 8n. -/
def highZeroLoss (n p : ℕ) : ℤ :=
  if p ≤ 4 * n then 6 else 1

/-- Compact high-prime offset. Add the factorial valuation σ separately. -/
def highOffset (n p : ℕ) : ℤ :=
  if p ≤ 8 * n then
    -7 * highLabelCount n p + 5 * highProtectedCount n p - highCorner n p - highZeroLoss n p
  else 0

/-- The four losses combine to give the compact offset. -/
theorem highOffset_bound (n p : ℕ) (hp : p ≤ 8 * n) {a b c d : ℤ}
    (ha : -2 * highProtectedCount n p ≤ a)
    (hb : -7 * (highLabelCount n p - highProtectedCount n p) ≤ b)
    (hc : -highCorner n p ≤ c) (hd : -highZeroLoss n p ≤ d) :
    highOffset n p ≤ a + b + c + d := by
  rw [highOffset, if_pos hp]
  omega

/-- The frozen high-prime profile before adding σ. -/
def highOffsetPiecewise (n p : ℕ) : ℤ :=
  if p ≤ 4 * n then
    -7 * (8 * (n : ℤ) - (p : ℤ) - 1)
      + 5 * (2 * (n : ℤ) + min (n : ℤ) (8 * (n : ℤ) - 2 * (p : ℤ)))
      - 6 - highCorner n p
  else if 3 * p ≤ 16 * n then
    if 2 * p ≤ 9 * n then
      4 - 3 * (p : ℤ) - 6 * (n : ℤ) - highCorner n p
    else
      7 * (p : ℤ) - 51 * (n : ℤ) - 1 - highCorner n p
  else if p ≤ 8 * n then
    -1 - 7 * (8 * (n : ℤ) - (p : ℤ))
      + 5 * min (n : ℤ) (8 * (n : ℤ) - (p : ℤ))
  else 0

/-- The comparison is an exact integer identity, including every boundary. -/
theorem highOffset_eq (n p : ℕ) : highOffset n p = highOffsetPiecewise n p := by
  unfold highOffset highOffsetPiecewise highLabelCount highProtectedCount highZeroLoss
  by_cases h4 : p ≤ 4 * n
  · have h8 : p ≤ 8 * n := by omega
    simp only [if_pos h4, if_pos h8] <;> ring
  by_cases h16 : 3 * p ≤ 16 * n
  · have h8 : p ≤ 8 * n := by omega
    by_cases h9 : 2 * p ≤ 9 * n
    · have hmax : max 0 (9 * (n : ℤ) - 2 * (p : ℤ) + 1) =
          9 * (n : ℤ) - 2 * (p : ℤ) + 1 := max_eq_right (by omega)
      simp only [if_neg h4, if_pos h16, if_pos h8, if_pos h9, hmax] <;> ring
    · have hmax : max 0 (9 * (n : ℤ) - 2 * (p : ℤ) + 1) = 0 :=
        max_eq_left (by omega)
      simp only [if_neg h4, if_pos h16, if_pos h8, if_neg h9, hmax] <;> ring
  by_cases h8 : p ≤ 8 * n
  · have hcorner : highCorner n p = 0 := by
      unfold highCorner
      apply max_eq_left
      by_cases hn : n = 0 <;> omega
    simp only [if_neg h4, if_neg h16, if_pos h8, hcorner] <;> ring
  · simp only [if_neg h4, if_neg h16, if_neg h8]

end KTheta6N
