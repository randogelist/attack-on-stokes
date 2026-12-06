import Frontdoor.GeometryContracts
import Frontdoor.AlphabetEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# FRONTDOOR: transfer from power comparisons to critical scale balance

The exponent identity cancels the denominator powers in the normalized
cylinder quantity. Two-sided comparisons for the actual prefix counts and
cover widths therefore imply positive finite bounds with explicit constants.

The comparisons remain hypotheses. This module does not claim that they
have already been established for the clipped cubic construction, and it
uses neither project research axiom.

The transfer holds for every nonnegative parameter, so in particular for
the required interior range `0 < s < 1`.

Static source candidate; no native compilation is asserted.
-/

namespace NumberTheory.Frontdoor

/-- The chosen exponent makes the count and width powers cancel. -/
theorem exponent_balance_identity (s : ℝ) (hs : 0 ≤ s) :
    1 - exponent s / 2 = s * (1 + exponent s) := by
  have hd : 1 + 2 * s ≠ 0 := by linarith
  unfold exponent
  field_simp [hd]
  <;> ring

/-- Cancellation uses only a positive scale and the exponent identity. -/
theorem rpow_scale_cancellation {q a s : ℝ} (hq : 0 < q)
    (hbalance : 1 - a / 2 = s * (1 + a)) :
    q ^ (1 - a / 2) * (q ^ (-(1 + a))) ^ s = 1 := by
  have hzero : (1 - a / 2) + (-(1 + a)) * s = 0 := by
    nlinarith only [hbalance]
  rw [← Real.rpow_mul hq.le (-(1 + a)) s,
    ← Real.rpow_add hq (1 - a / 2) ((-(1 + a)) * s),
    hzero, Real.rpow_zero]

/-- Pointwise quantitative transfer. The lower comparisons imply that
`N` and `D` are positive, so their positivity is not an extra premise. -/
theorem scale_balance_bounds {q N D a s cN CN cD CD : ℝ}
    (hq : 0 < q) (hs : 0 ≤ s)
    (hbalance : 1 - a / 2 = s * (1 + a))
    (hcN : 0 < cN) (hCN : 0 < CN) (hcD : 0 < cD) (hCD : 0 < CD)
    (hNlo : cN * q ^ (1 - a / 2) ≤ N)
    (hNhi : N ≤ CN * q ^ (1 - a / 2))
    (hDlo : cD * q ^ (-(1 + a)) ≤ D)
    (hDhi : D ≤ CD * q ^ (-(1 + a))) :
    cN * cD ^ s ≤ N * D ^ s ∧ N * D ^ s ≤ CN * CD ^ s := by
  have hcountPower : 0 < q ^ (1 - a / 2) :=
    Real.rpow_pos_of_pos hq _
  have hwidthPower : 0 < q ^ (-(1 + a)) :=
    Real.rpow_pos_of_pos hq _
  have hNpos : 0 < N := (mul_pos hcN hcountPower).trans_le hNlo
  have hDpos : 0 < D := (mul_pos hcD hwidthPower).trans_le hDlo
  have hmodel (A B : ℝ) (hB : 0 ≤ B) :
      (A * q ^ (1 - a / 2)) * (B * q ^ (-(1 + a))) ^ s =
        A * B ^ s := by
    rw [Real.mul_rpow hB hwidthPower.le]
    calc
      (A * q ^ (1 - a / 2)) * (B ^ s * (q ^ (-(1 + a))) ^ s) =
          (A * B ^ s) * (q ^ (1 - a / 2) * (q ^ (-(1 + a))) ^ s) := by
            ring
      _ = A * B ^ s := by
        rw [rpow_scale_cancellation hq hbalance, mul_one]
  have hDpowlo : (cD * q ^ (-(1 + a))) ^ s ≤ D ^ s :=
    Real.rpow_le_rpow (mul_nonneg hcD.le hwidthPower.le) hDlo hs
  have hDpowhi : D ^ s ≤ (CD * q ^ (-(1 + a))) ^ s :=
    Real.rpow_le_rpow hDpos.le hDhi hs
  constructor
  · calc
      cN * cD ^ s =
          (cN * q ^ (1 - a / 2)) * (cD * q ^ (-(1 + a))) ^ s :=
        (hmodel cN cD hcD.le).symm
      _ ≤ N * D ^ s :=
        mul_le_mul hNlo hDpowlo
          (Real.rpow_nonneg (mul_nonneg hcD.le hwidthPower.le) s) hNpos.le
  · calc
      N * D ^ s ≤
          (CN * q ^ (1 - a / 2)) * (CD * q ^ (-(1 + a))) ^ s :=
        mul_le_mul hNhi hDpowhi
          (Real.rpow_nonneg hDpos.le s) (mul_nonneg hCN.le hcountPower.le)
      _ = CN * CD ^ s := hmodel CN CD hCD.le

/-- Eventual comparison bounds produce the displayed positive constants
at the same threshold. No convergence or growth premise is needed here. -/
theorem eventual_scale_balance_with_constants
    (q N D : ℕ → ℝ) (a s cN CN cD CD : ℝ) (n₀ : ℕ)
    (hs : 0 ≤ s) (hbalance : 1 - a / 2 = s * (1 + a))
    (hq : ∀ n : ℕ, n₀ ≤ n → 0 < q n)
    (hcN : 0 < cN) (hCN : 0 < CN) (hcD : 0 < cD) (hCD : 0 < CD)
    (hcounts : ∀ n : ℕ, n₀ ≤ n →
      cN * (q n) ^ (1 - a / 2) ≤ N n ∧
      N n ≤ CN * (q n) ^ (1 - a / 2))
    (hwidths : ∀ n : ℕ, n₀ ≤ n →
      cD * (q n) ^ (-(1 + a)) ≤ D n ∧
      D n ≤ CD * (q n) ^ (-(1 + a))) :
    0 < cN * cD ^ s ∧ 0 < CN * CD ^ s ∧
      ∀ n : ℕ, n₀ ≤ n →
        cN * cD ^ s ≤ N n * (D n) ^ s ∧
        N n * (D n) ^ s ≤ CN * CD ^ s := by
  refine ⟨mul_pos hcN (Real.rpow_pos_of_pos hcD s),
    mul_pos hCN (Real.rpow_pos_of_pos hCD s), ?_⟩
  intro n hn
  exact scale_balance_bounds (hq n hn) hs hbalance hcN hCN hcD hCD
    (hcounts n hn).1 (hcounts n hn).2 (hwidths n hn).1 (hwidths n hn).2

/-- The exact critical-balance conclusion for FRONTDOOR follows from
power comparisons for its fixed counts and cover widths. The witnesses
are explicitly `cN * cD ^ s`, `CN * CD ^ s`, and `n₀`. -/
theorem critical_balance_of_power_comparisons
    (b : ℕ) (s : ℝ) (hs : 0 ≤ s) (cN CN cD CD : ℝ) (n₀ : ℕ)
    (hcN : 0 < cN) (hCN : 0 < CN) (hcD : 0 < cD) (hCD : 0 < CD)
    (hcounts : ∀ n : ℕ, n₀ ≤ n →
      cN * (denom b n : ℝ) ^ (1 - exponent s / 2) ≤
        (prefixCount b s n : ℝ) ∧
      (prefixCount b s n : ℝ) ≤
        CN * (denom b n : ℝ) ^ (1 - exponent s / 2))
    (hwidths : ∀ n : ℕ, n₀ ≤ n →
      cD * (denom b n : ℝ) ^ (-(1 + exponent s)) ≤ coverWidth b s n ∧
      coverWidth b s n ≤ CD * (denom b n : ℝ) ^ (-(1 + exponent s))) :
    ∃ c C : ℝ, ∃ n₀ : ℕ,
      0 < c ∧ 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
        c ≤ (prefixCount b s n : ℝ) * coverWidth b s n ^ s ∧
        (prefixCount b s n : ℝ) * coverWidth b s n ^ s ≤ C := by
  have hq : ∀ n : ℕ, n₀ ≤ n → 0 < (denom b n : ℝ) := by
    intro n _
    have hqn : 0 < denom b n := by
      unfold denom
      exact Nat.succ_pos _
    exact_mod_cast hqn
  have hbounds := eventual_scale_balance_with_constants
    (fun n => (denom b n : ℝ)) (fun n => (prefixCount b s n : ℝ))
    (coverWidth b s) (exponent s) s cN CN cD CD n₀ hs
    (exponent_balance_identity s hs) hq hcN hCN hcD hCD hcounts hwidths
  exact ⟨cN * cD ^ s, CN * CD ^ s, n₀, hbounds⟩

end NumberTheory.Frontdoor
