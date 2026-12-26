import TheEndOfRH.GL2LitSymClassical.main

/-!
The reciprocal Euler polynomial has a second-order inhomogeneous recurrence.
At x ≥ 4 it dominates the coefficients of (1−T)^(-4). At any squared real
input its differences at distance two are squares. In particular every native
Euler coefficient is nonnegative without any hypothesis on the lifts.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler
open scoped NumberField Classical BigOperators

/-- Multiply the reciprocal series by the quadratic factor. -/
theorem factor_balance (x : ℝ) (n : ℕ) :
    factor x (n+2) - (x-2) * factor x (n+1) + factor x n = (n : ℝ) + 3 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [factor] <;> ring
  | one => norm_num [factor] <;> ring
  | more n h₀ h₁ =>
    have hstep : factor x (n+4) = x * factor x (n+3) -
        (2*x-2) * factor x (n+2) + x * factor x (n+1) - factor x n := by
      rw [factor]
    change factor x (n+3) - (x-2) * factor x (n+2) + factor x (n+1) =
      ((n+1 : ℕ) : ℝ) + 3 at h₁
    change factor x (n+4) - (x-2) * factor x (n+3) + factor x (n+2) =
      ((n+2 : ℕ) : ℝ) + 3
    push_cast at h₁ ⊢
    linear_combination hstep + 2 * h₁ - h₀

/-- The lower bound is sharp at x = 4, including its first difference. -/
theorem factor_cubic_aux {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    ((n : ℝ)+1) * ((n : ℝ)+2) * ((n : ℝ)+3) ≤ 6 * factor x n ∧
    ((n : ℝ)+2) * ((n : ℝ)+3) ≤ 2 * (factor x (n+1) - factor x n) := by
  induction n with
  | zero => norm_num [factor] <;> linarith only [hx]
  | succ n ih =>
    obtain ⟨hl, hd⟩ := ih
    have hc : 0 ≤ factor x (n+1) := by
      have h₀ : 0 ≤ ((n : ℝ)+1) * ((n : ℝ)+2) * ((n : ℝ)+3) := by positivity
      have h₁ : 0 ≤ ((n : ℝ)+2) * ((n : ℝ)+3) := by positivity
      linarith only [h₀, h₁, hl, hd]
    have hδ := mul_nonneg (sub_nonneg.mpr hx) hc
    have hb := factor_balance x n
    push_cast
    constructor
    · linear_combination hl + 3 * hd
    · linear_combination hd + 2 * hδ - 2 * hb

theorem factor_cubic {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    ((n : ℝ)+1) * ((n : ℝ)+2) * ((n : ℝ)+3) / 6 ≤ factor x n := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6), mul_comm (factor x n)]
  exact (factor_cubic_aux hx n).1

theorem factor_linear {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    (n : ℝ) + 1 ≤ factor x n := by
  have hm : 0 ≤ (n : ℝ) * ((n : ℝ)+1) * ((n : ℝ)+5) := by positivity
  have hl := (factor_cubic_aux hx n).1
  nlinarith only [hm, hl]

theorem factor_two {x : ℝ} (hx : 4 ≤ x) {n : ℕ} (hn : 0 < n) :
    2 ≤ factor x n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  linarith only [h, factor_linear hx n]

/-- Chebyshev polynomials U_n evaluated at r/2. -/
def eulerPoly (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => r
  | n + 2 => r * eulerPoly r (n+1) - eulerPoly r n

theorem eulerPoly_invariant (r : ℝ) (n : ℕ) :
    eulerPoly r n ^ 2 + eulerPoly r (n+1) ^ 2 -
      r * eulerPoly r n * eulerPoly r (n+1) = 1 := by
  induction n with
  | zero => norm_num [eulerPoly] <;> ring
  | succ n ih =>
    change eulerPoly r (n+1) ^ 2 + eulerPoly r (n+2) ^ 2 -
      r * eulerPoly r (n+1) * eulerPoly r (n+2) = 1
    have hstep : eulerPoly r (n+2) = r * eulerPoly r (n+1) - eulerPoly r n := by
      rw [eulerPoly]
    rw [hstep]
    linear_combination ih

theorem eulerPoly_balance (r : ℝ) (n : ℕ) :
    eulerPoly r (n+2)^2 - (r^2-2) * eulerPoly r (n+1)^2 +
      eulerPoly r n ^ 2 = 2 := by
  have hstep : eulerPoly r (n+2) = r * eulerPoly r (n+1) - eulerPoly r n := by
    rw [eulerPoly]
  rw [hstep]
  linear_combination 2 * eulerPoly_invariant r n

/-- The local two-step coefficient difference is a square for all r. -/
theorem factor_sq_sub (r : ℝ) (n : ℕ) :
    factor (r^2) (n+2) - factor (r^2) n = eulerPoly r (n+2)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [factor, eulerPoly] <;> ring
  | one => norm_num [factor, eulerPoly] <;> ring
  | more n h₀ h₁ =>
    have hb := factor_balance (r^2) n
    have hc := factor_balance (r^2) (n+2)
    have hs := eulerPoly_balance r (n+2)
    push_cast at hc
    linear_combination hc - hb - hs + (r^2-2) * h₁ - h₀

theorem factor_sq_nonneg (r : ℝ) (n : ℕ) : 0 ≤ factor (r^2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [factor]
  | one => simpa only [factor] using sq_nonneg r
  | more n h₀ _ =>
    linarith only [h₀, factor_sq_sub r n, sq_nonneg (eulerPoly r (n+2))]

theorem factor_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ factor x n := by
  simpa only [Real.sq_sqrt hx] using factor_sq_nonneg (Real.sqrt x) n

universe u
variable {K : Type u} [Field K] [NumberField K]

theorem eulerWeight_nonneg (F : CuspEigen K) (z : PrimePlace K →₀ ℕ) :
    0 ≤ eulerWeight F z := by
  unfold eulerWeight
  exact Finset.prod_nonneg fun v _ => factor_sq_nonneg ‖eigenvalue F v‖ (z v)

theorem eulerTerm_nonneg (F : CuspEigen K) (j : ℕ) (z : PrimePlace K →₀ ℕ) :
    0 ≤ eulerTerm F j z := by
  unfold eulerTerm
  split
  · exact eulerWeight_nonneg F z
  · exact le_rfl

theorem eulerSeries_nonneg (F : CuspEigen K) (j : ℕ) : 0 ≤ eulerSeries F j := by
  unfold eulerSeries
  exact tsum_nonneg (eulerTerm_nonneg F j)

end R07GL2.LitSym
end
