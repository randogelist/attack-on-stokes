import RHRed.GIGAGP.M149
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Quantitative reduction in §3 of Dirichlet_GRH_149.
The explicit formula, the prime-power estimate and the two numerical
certificates are inputs. No analytic hypothesis is built into U.
-/

set_option autoImplicit false
namespace GPArithmetic.M149
noncomputable section
open Real Finset

/-- R on the grid y = qt + 1, with the primes indexed by the progression. -/
def gridR (q t : ℕ) : ℝ :=
  ∑ j ∈ (Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
    (((q : ℝ) * t + 1) - (q * (j : ℝ) + 1)) * log ((q * j + 1 : ℕ) : ℝ)

theorem gridR_eq (q t : ℕ) : gridR q t = q * log (U q t : ℝ) := by
  unfold U gridR
  rw [Nat.cast_prod, Real.log_prod, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjt := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub hjt]
    ring
  · intro j _
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by positivity)

/-- P on a real argument. Both indices can be cut off at floor y. -/
def powerTail (q : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 2 ⌊y⌋₊).filter Nat.Prime,
    ∑ k ∈ (Icc 2 ⌊y⌋₊).filter (fun k => p ^ k ≡ 1 [MOD q]),
      max (y - (p : ℝ) ^ k) 0 * log (p : ℝ)

def mass (y : ℝ) := y * √y
def zeroCost (q : ℕ) : ℝ :=
  if q = 2 then 0.30 else log q - 1.414 + (3 - log q) / Nat.totient q
def explicitError (q : ℕ) (y : ℝ) : ℝ :=
  (7 + 3 * log q + (1 + log q / log 2) * log y) / √y + (26 + log q) / y
def powerLoss (Y : ℝ) : ℝ := 0.555 + 1.575 * Y ^ (-(1 : ℝ) / 6)
def mainRatio (Y X : ℝ) : ℝ :=
  (4 * Y ^ 2 - X ^ 2) / (2 * (4 * mass Y + mass X))

structure AnalyticEstimates : Prop where
  explicit_formula : ∀ q t : ℕ, 2 ≤ q → ∀ Y : ℝ, 8 ≤ Y →
    let y := (q : ℝ) * t + 1
    Y ≤ y →
    |gridR q t + powerTail q y - y ^ 2 / (2 * Nat.totient q : ℝ)| ≤
      mass y * (zeroCost q + explicitError q Y)

structure NumericalEstimates : Prop where
  powers : ∀ q : ℕ, 2 ≤ q → ∀ y : ℝ, 8 ≤ y →
    powerTail q y ≤ mass y * ((2 / 3) * 1.387 +
      (3 / 4) * 3.5 * y ^ (-(1 : ℝ) / 6))
  powers_mono : ∀ q : ℕ, 2 ≤ q → Monotone (powerTail q)
  margin : ∀ q n : ℕ, 2 ≤ q → q < n → (100 ≤ q ∨ 256 ≤ n) →
    let Y := (q : ℝ) * (n * (n + q) : ℕ)
    let X := (q : ℝ) * (2 * n ^ 2 : ℕ)
    explicitError q Y + powerLoss Y ≤ mainRatio Y X / Nat.totient q - zeroCost q
  finite : ∀ q n : ℕ, 2 ≤ q → q < n → q < 100 → n < 256 → A q n ≤ B q n

structure ForwardEstimates : Prop extends AnalyticEstimates, NumericalEstimates

private theorem mass_mono {y x : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    mass y ≤ mass x :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (hy.trans h)

private theorem scaled_mass {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hx : 0 < x) (hy : 0 < y) (h : a * x ≤ b * y) :
    a ^ 2 * mass x ≤ b ^ 2 * mass y := by
  have hb := ha.trans_le hab
  have hs : a * √x ≤ b * √y := by
    have hsq : (a * √x) ^ 2 ≤ (b * √y) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
      simpa only [sq, mul_assoc] using mul_le_mul hab h (by positivity) hb.le
    exact le_of_sq_le_sq hsq (by positivity)
  unfold mass
  calc
    _ = (a * x) * (a * √x) := by ring
    _ ≤ (b * y) * (b * √y) := mul_le_mul h hs (by positivity) (by positivity)
    _ = _ := by ring

/-- Adding one to both arguments improves the main-term ratio. -/
theorem mainRatio_shift {Y X : ℝ} (hy : 0 < Y) (h : Y ≤ X) (h2 : X ≤ 2 * Y) :
    mainRatio Y X ≤ mainRatio (Y + 1) (X + 1) := by
  have hx := hy.trans_le h
  have hxy : Y * (X + 1) ≤ (Y + 1) * X := by linarith
  have hden : Y ^ 2 * (2 * (4 * mass (Y + 1) + mass (X + 1))) ≤
      (Y + 1) ^ 2 * (2 * (4 * mass Y + mass X)) := by
    linarith only [scaled_mass hy (show Y ≤ Y + 1 by linarith)
      (show 0 < Y + 1 by positivity) hy (le_of_eq (mul_comm _ _)),
      scaled_mass hy (show Y ≤ Y + 1 by linarith)
        (show 0 < X + 1 by positivity) hx hxy]
  have hnum : (Y + 1) ^ 2 * (4 * Y ^ 2 - X ^ 2) ≤
      Y ^ 2 * (4 * (Y + 1) ^ 2 - (X + 1) ^ 2) := by
    linarith only [pow_le_pow_left₀ (by positivity) hxy 2]
  have hn : 0 ≤ 4 * Y ^ 2 - X ^ 2 := by
    linarith only [pow_le_pow_left₀ hx.le h2 2]
  have hd : 0 < 2 * (4 * mass Y + mass X) := by unfold mass; positivity
  have hd' : 0 < 2 * (4 * mass (Y + 1) + mass (X + 1)) := by unfold mass; positivity
  unfold mainRatio
  rw [div_le_div_iff₀ hd hd']
  apply le_of_mul_le_mul_left _ (show 0 < Y ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hden hn, mul_le_mul_of_nonneg_right hnum hd.le]

private theorem quantitative {y x Y φ P Q R S Z : ℝ}
    (hy : 0 < Y) (hy' : Y ≤ y) (hx : y ≤ x) (hφ : 0 < φ)
    (hR : |R + P - y ^ 2 / (2 * φ)| ≤ mass y * Z)
    (hS : |S + Q - x ^ 2 / (2 * φ)| ≤ mass x * Z)
    (hP : P ≤ mass y * ((2 / 3) * 1.387 + (3 / 4) * 3.5 * y ^ (-(1 : ℝ) / 6)))
    (hPQ : P ≤ Q) (hm : Z + powerLoss Y ≤ mainRatio y x / φ) :
    S ≤ 4 * R := by
  have yp := hy.trans_le hy'
  have xp := yp.trans_le hx
  have mp : 0 < mass y := by unfold mass; positivity
  have mx : 0 < mass x := by unfold mass; positivity
  have d : 0 < 2 * (4 * mass y + mass x) := by positivity
  have hr := Real.rpow_le_rpow_of_nonpos hy hy' (show -(1 : ℝ) / 6 ≤ 0 by norm_num)
  have hloss : 0 ≤ powerLoss Y := by unfold powerLoss; positivity
  have hpow : 3 * P ≤ (4 * mass y + mass x) * powerLoss Y := by
    have hh := mul_le_mul_of_nonneg_right (mass_mono yp.le hx) hloss
    unfold powerLoss at hh ⊢
    linarith only [hP, mp, mul_le_mul_of_nonneg_left hr mp.le, hh]
  have hmain : (4 * mass y + mass x) * (Z + powerLoss Y) ≤
      4 * (y ^ 2 / (2 * φ)) - x ^ 2 / (2 * φ) := by
    rw [mainRatio, le_div_iff₀ hφ, le_div_iff₀ d] at hm
    rw [← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity : 0 < 2 * φ)]
    linarith only [hm]
  linarith only [(abs_le.mp hR).1, (abs_le.mp hS).2, hPQ, hmain, hpow]

private theorem cast_grid_pos (q t : ℕ) : 0 < (U q t : ℝ) := by
  unfold U
  rw [Nat.cast_prod]
  apply Finset.prod_pos
  intro j _
  rw [Nat.cast_pow]
  positivity

theorem comparison_of_grid {q n : ℕ} (hq : 2 ≤ q)
    (h : gridR q (2 * n ^ 2) ≤ 4 * gridR q (n * (n + q))) :
    A q n ≤ B q n := by
  rw [gridR_eq, gridR_eq, mul_left_comm] at h
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv : (U q (2 * n ^ 2) : ℝ) ≤ (U q (n * (n + q)) : ℝ) ^ 4 := by
    rw [← Real.log_le_log_iff (cast_grid_pos _ _) (pow_pos (cast_grid_pos _ _) 4),
      Real.log_pow]
    simpa only [Nat.cast_ofNat] using le_of_mul_le_mul_left h hp
  unfold A B
  exact_mod_cast hv

set_option maxHeartbeats 1000000 in
theorem comparison_of_forwardEstimates (h : ForwardEstimates) {q n : ℕ}
    (hq : 2 ≤ q) (hn : q < n) : A q n ≤ B q n := by
  by_cases large : 100 ≤ q ∨ 256 ≤ n
  · let Y := (q : ℝ) * (n * (n + q) : ℕ)
    let X := (q : ℝ) * (2 * n ^ 2 : ℕ)
    have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have nq : (q : ℝ) ≤ n := by exact_mod_cast hn.le
    have n2 := q2.trans nq
    have hY : 8 ≤ Y := by
      unfold Y
      push_cast
      exact (show (8 : ℝ) ≤ 2 * (2 * (2 + 2)) by norm_num).trans
        (mul_le_mul q2 (mul_le_mul n2 (add_le_add n2 q2) (by norm_num)
          (by positivity)) (by norm_num) (by positivity))
    have hYX : Y ≤ X := by
      unfold Y X
      push_cast
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
      nlinarith only [mul_le_mul_of_nonneg_left nq (Nat.cast_nonneg n)]
    have hX : X ≤ 2 * Y := by
      unfold Y X
      push_cast
      linarith only [show 0 ≤ (q : ℝ) ^ 2 * n by positivity]
    have hp : 0 < Y := by linarith
    have hφ : (0 : ℝ) < Nat.totient q := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
    have hm : zeroCost q + explicitError q Y + powerLoss Y ≤ mainRatio (Y + 1) (X + 1) /
        Nat.totient q := by
      have m : explicitError q Y + powerLoss Y ≤ mainRatio Y X / Nat.totient q - zeroCost q :=
        h.margin q n hq hn large
      linarith only [m, div_le_div_of_nonneg_right (mainRatio_shift hp hYX hX) hφ.le]
    apply comparison_of_grid hq
    have ey := h.explicit_formula q (n * (n + q)) hq Y hY (show Y ≤ Y + 1 by linarith)
    have ex := h.explicit_formula q (2 * n ^ 2) hq Y hY (show Y ≤ X + 1 by linarith)
    have hyx : Y + 1 ≤ X + 1 := by linarith
    exact quantitative hp (show Y ≤ Y + 1 by linarith) hyx hφ ey ex
      (h.powers q hq (Y + 1) (by linarith)) (h.powers_mono q hq hyx) hm
  · exact h.finite q n hq hn (by omega) (by omega)

#print axioms comparison_of_forwardEstimates
end
end GPArithmetic.M149
