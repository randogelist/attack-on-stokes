import OddZetaConditional.Zeta3ReciprocalCubes
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# An unconditional finite enclosure for the actual zeta(3)

The ordinary positive p-series and telescoping reciprocal squares give

  H_N^(3) + 1 / (2 * (N + 1)^2) <= zeta(3)
  zeta(3) <= H_N^(3) + 1 / (2 * N^2),       N > 0.

The order-six specialization proves 6/5 < zeta(3) < 29/24. Exact rational
comparison then gives a finite enclosure around the actual order-two
determinant root, already identified in Zeta3ReciprocalCubes.

There is no assumed enclosure, irrationality result, irrationality measure,
prime-sum estimate, or custom axiom. This module does not prove a global
determinant enclosure or cofinal occurrence of arithmetic certificates.

PREPARED_SOURCE: static review only. No local Lean execution, native
elaboration, kernel audit, or certification is claimed.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnZeta.Zeta3FiniteEnclosure

def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (3 : ℕ)

def partialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, reciprocal n

/-- A summable sequence whose consecutive differences telescope. -/
def squareTail (N n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 / (((n + N : ℕ) : ℝ) ^ (2 : ℕ)))

def squareDifference (N n : ℕ) : ℝ :=
  squareTail N n - squareTail N (n + 1)

theorem reciprocal_summable : Summable reciprocal := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have he : reciprocal =
      fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by
    funext n
    simp only [reciprocal, Nat.cast_add, Nat.cast_one]
  rw [he]
  exact (summable_nat_add_iff 1).2 h

/-- The value is Mathlib's actual Riemann zeta function at three. -/
theorem zeta3_real_tsum : oddZeta 1 = ∑' n : ℕ, reciprocal n := by
  have hC : riemannZeta (3 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (3 : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)
  have h : riemannZeta (3 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (3 : ℕ) := by
    simpa only [Complex.cpow_ofNat] using hC
  have hc : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (3 : ℕ)) =
      Complex.ofReal (∑' n : ℕ, reciprocal n) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [reciprocal]
  have ho : oddZeta 1 = (riemannZeta (3 : ℂ)).re := by
    norm_num [oddZeta]
  rw [ho, h, hc, Complex.ofReal_re]

theorem squareTail_summable (N : ℕ) : Summable (squareTail N) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs := (summable_nat_add_iff N).2 h
  exact hs.mul_left (1 / 2 : ℝ)

theorem squareDifference_summable (N : ℕ) :
    Summable (squareDifference N) := by
  exact (squareTail_summable N).sub
    ((summable_nat_add_iff 1).2 (squareTail_summable N))

theorem tsum_squareDifference (N : ℕ) :
    (∑' n : ℕ, squareDifference N n) = squareTail N 0 := by
  change (∑' n : ℕ, (squareTail N n - squareTail N (n + 1))) = _
  rw [Summable.tsum_sub (squareTail_summable N)
    ((summable_nat_add_iff 1).2 (squareTail_summable N))]
  have hsplit := Summable.tsum_eq_zero_add (squareTail_summable N)
  linarith only [hsplit]

/-- The lower endpoint of the telescoping comparison at a real index. -/
private theorem cube_le_square_difference (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ^ (3 : ℕ) ≤
      (1 / 2 : ℝ) * (1 / x ^ (2 : ℕ)) -
        (1 / 2 : ℝ) * (1 / (x + 1) ^ (2 : ℕ)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hid :
      (1 / 2 : ℝ) * (1 / x ^ (2 : ℕ)) -
        (1 / 2 : ℝ) * (1 / (x + 1) ^ (2 : ℕ)) -
          1 / (x + 1) ^ (3 : ℕ) =
        (3 * x + 1) / (2 * x ^ (2 : ℕ) * (x + 1) ^ (3 : ℕ)) := by
    field_simp [hx.ne', hx1.ne'] <;> ring
  have hnonneg :
      0 ≤ (3 * x + 1) / (2 * x ^ (2 : ℕ) * (x + 1) ^ (3 : ℕ)) := by
    positivity
  linarith only [hid, hnonneg]

/-- The upper endpoint of the same telescoping comparison. -/
private theorem square_difference_le_cube (x : ℝ) (hx : 0 < x) :
    (1 / 2 : ℝ) * (1 / x ^ (2 : ℕ)) -
      (1 / 2 : ℝ) * (1 / (x + 1) ^ (2 : ℕ)) ≤
        1 / x ^ (3 : ℕ) := by
  have hx1 : 0 < x + 1 := by linarith
  have hid :
      1 / x ^ (3 : ℕ) -
        ((1 / 2 : ℝ) * (1 / x ^ (2 : ℕ)) -
          (1 / 2 : ℝ) * (1 / (x + 1) ^ (2 : ℕ))) =
        (3 * x + 2) / (2 * x ^ (3 : ℕ) * (x + 1) ^ (2 : ℕ)) := by
    field_simp [hx.ne', hx1.ne'] <;> ring
  have hnonneg :
      0 ≤ (3 * x + 2) / (2 * x ^ (3 : ℕ) * (x + 1) ^ (2 : ℕ)) := by
    positivity
  linarith only [hid, hnonneg]

private theorem reciprocal_tail_upper (N n : ℕ) (hN : 0 < N) :
    reciprocal (n + N) ≤ squareDifference N n := by
  have hpos : 0 < n + N := by omega
  have hx : 0 < ((n + N : ℕ) : ℝ) := by exact_mod_cast hpos
  have h := cube_le_square_difference ((n + N : ℕ) : ℝ) hx
  simpa [reciprocal, squareDifference, squareTail, Nat.cast_add,
    add_assoc, add_comm, add_left_comm] using h

private theorem reciprocal_tail_lower (N n : ℕ) :
    squareDifference (N + 1) n ≤ reciprocal (n + N) := by
  have hx : 0 < ((n + N + 1 : ℕ) : ℝ) := by positivity
  have h := square_difference_le_cube ((n + N + 1 : ℕ) : ℝ) hx
  simpa [reciprocal, squareDifference, squareTail, Nat.cast_add,
    add_assoc, add_comm, add_left_comm,
    show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- Elementary p-series enclosure, obtained from absolutely convergent
telescoping sums. The hypothesis only says that the cutoff is positive. -/
theorem zeta3_tail_enclosure (N : ℕ) (hN : 0 < N) :
    partialSum N + squareTail (N + 1) 0 ≤ oddZeta 1 ∧
      oddZeta 1 ≤ partialSum N + squareTail N 0 := by
  have ht : Summable (fun n : ℕ => reciprocal (n + N)) :=
    (summable_nat_add_iff N).2 reciprocal_summable
  have hl := Summable.tsum_le_tsum
    (fun n => reciprocal_tail_lower N n) (squareDifference_summable (N + 1)) ht
  have hu := Summable.tsum_le_tsum
    (fun n => reciprocal_tail_upper N n hN) ht (squareDifference_summable N)
  rw [tsum_squareDifference] at hl hu
  have hsplit := Summable.sum_add_tsum_nat_add N reciprocal_summable
  rw [← zeta3_real_tsum] at hsplit
  change partialSum N + (∑' n : ℕ, reciprocal (n + N)) = oddZeta 1 at hsplit
  constructor <;> linarith only [hl, hu, hsplit]

theorem partialSum_six : partialSum 6 = (28567 / 24000 : ℝ) := by
  norm_num [partialSum, reciprocal, Finset.sum_range_succ]

/-- The finite rational enclosure used by all subsequent specializations. -/
theorem zeta3_six_term_enclosure :
    (28567 / 24000 : ℝ) + 1 / 98 ≤ oddZeta 1 ∧
      oddZeta 1 ≤ (28567 / 24000 : ℝ) + 1 / 72 := by
  have h := zeta3_tail_enclosure 6 (by decide)
  constructor
  · calc
      (28567 / 24000 : ℝ) + 1 / 98 =
          partialSum 6 + squareTail 7 0 := by
            rw [partialSum_six]
            norm_num [squareTail]
      _ ≤ oddZeta 1 := h.1
  · calc
      oddZeta 1 ≤ partialSum 6 + squareTail 6 0 := h.2
      _ = (28567 / 24000 : ℝ) + 1 / 72 := by
        rw [partialSum_six]
        norm_num [squareTail]

theorem zeta3_finite_interval :
    (6 / 5 : ℝ) < oddZeta 1 ∧ oddZeta 1 < (29 / 24 : ℝ) := by
  constructor
  · calc
      (6 / 5 : ℝ) < (28567 / 24000 : ℝ) + 1 / 98 := by norm_num
      _ ≤ oddZeta 1 := zeta3_six_term_enclosure.1
  · calc
      oddZeta 1 ≤ (28567 / 24000 : ℝ) + 1 / 72 :=
        zeta3_six_term_enclosure.2
      _ < (29 / 24 : ℝ) := by norm_num

/-- A sharper finite enclosure around the actual order-two determinant
root. This does not assume the global DeterminantEnclosure proposition. -/
theorem zeta3_root_two_error_bounds :
    (determinantRoot 3 2 : ℝ) + 1 / 101 < oddZeta 1 ∧
      oddZeta 1 < (determinantRoot 3 2 : ℝ) + 1 / 72 := by
  rw [Zeta3ReciprocalCubes.determinantRoot_two]
  constructor
  · calc
      ((4887 / 4105 : ℚ) : ℝ) + 1 / 101 <
          (28567 / 24000 : ℝ) + 1 / 98 := by norm_num
      _ ≤ oddZeta 1 := zeta3_six_term_enclosure.1
  · calc
      oddZeta 1 ≤ (28567 / 24000 : ℝ) + 1 / 72 :=
        zeta3_six_term_enclosure.2
      _ < ((4887 / 4105 : ℚ) : ℝ) + 1 / 72 := by norm_num

/-- The original order-two finite enclosure, now without an analytic
provider argument. Only this fixed order is asserted here. -/
theorem determinantRoot_two_enclosure :
    (determinantRoot 3 2 : ℝ) < oddZeta 1 ∧
      oddZeta 1 ≤ (determinantRoot 3 2 : ℝ) + 1 / 36 := by
  have h := zeta3_root_two_error_bounds
  constructor <;> linarith only [h.1, h.2]

end AttackOnZeta.Zeta3FiniteEnclosure
