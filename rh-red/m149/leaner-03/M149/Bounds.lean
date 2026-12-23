import M149.Search
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Adapted from randogelist/attack-on-stokes at 70d93ae3eadebcfaa35076f32ce60d81d31e1015.
set_option maxHeartbeats 4000000

-- Adapted from Forward.lean

/-!
Quantitative reduction in §3 of Dirichlet_GRH_149.
The explicit formula, the prime-power estimate and the two numerical
certificates are inputs. No analytic hypothesis is built into U.
-/

set_option autoImplicit false
namespace M149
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

end
end M149

-- Adapted from ForwardExtra.lean

/-!
Numerical lemmas for the forward implication. The large-modulus range is
handled directly by coarse rational bounds. No zero estimate is used in
these numerical arguments.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace M149
noncomputable section
open Real Finset

private theorem sum_cutoff {f : ℝ → ℕ → ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ x i, 0 ≤ f x i) (hm : ∀ i, Monotone (fun x => f x i)) :
    Monotone (fun x => ∑ i ∈ (Icc 2 ⌊x⌋₊).filter P, f x i) := by
  intro x y h
  refine (Finset.sum_le_sum (s := (Icc 2 ⌊x⌋₊).filter P) (fun i _ => hm i h)).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨hi.1.1, hi.1.2.trans (Nat.floor_mono h)⟩, hi.2⟩
  · exact fun i _ _ => hp y i

theorem powerTail_mono (q : ℕ) : Monotone (powerTail q) := by
  unfold powerTail
  refine sum_cutoff Nat.Prime ?_ ?_
  · intro x p
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg p)
  · intro p
    refine sum_cutoff (fun k => p ^ k ≡ 1 [MOD q]) ?_ ?_
    · exact fun x k => mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg p)
    · intro k x y h
      exact mul_le_mul_of_nonneg_right
        (max_le_max (sub_le_sub h le_rfl) le_rfl) (Real.log_natCast_nonneg p)

private theorem half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

private theorem log_ratio_le (q : ℕ) : log q / log 2 ≤ 2 * log q := by
  rw [div_le_iff₀ (by linarith [half_log_two] : (0 : ℝ) < log 2)]
  linarith only [mul_le_mul_of_nonneg_left half_log_two (Real.log_natCast_nonneg q)]

/-- Bound the error at the unshifted grid point without differentiating. -/
theorem explicitError_anti (q : ℕ) {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    explicitError q y ≤ explicitError q x := by
  have x0 : 0 < x := by linarith
  have y0 := x0.trans_le hxy
  have sx : 0 < √x := by positivity
  have sy : 0 < √y := by positivity
  have lq := Real.log_natCast_nonneg q
  have lx : 1 ≤ log x := by
    have e := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (by linarith : (2 : ℝ) ^ 2 ≤ x)
    rw [Real.log_pow] at e
    norm_num at e
    linarith only [e, half_log_two]
  let b := 1 + log q / log 2
  have bp : 0 ≤ b := add_nonneg zero_le_one
    (div_nonneg lq (by linarith [half_log_two]))
  have hbase : 2 * b ≤ 7 + 3 * log q + b * log x := by
    have hb : b ≤ 1 + 2 * log q := add_le_add le_rfl (log_ratio_le q)
    linarith only [hb, lq, mul_le_mul_of_nonneg_left lx bp]
  have z := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne', Real.log_sqrt y0.le, Real.log_sqrt x0.le,
    le_sub_iff_add_le, le_div_iff₀ sx] at z
  have u := mul_le_mul_of_nonneg_left z bp
  have v := mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
  unfold explicitError
  apply add_le_add
  · rw [div_le_div_iff₀ sy sx]
    unfold b at u v
    linarith only [u, v]
  · exact div_le_div_of_nonneg_left (by positivity) x0 hxy

/-- Equation (2), only at the two grid arguments the comparison uses. -/
def GridFormula : Prop :=
  ∀ q t : ℕ, 2 ≤ q →
    let y := (q : ℝ) * t + 1
    8 ≤ y →
    |gridR q t + powerTail q y - y ^ 2 / (2 * Nat.totient q : ℝ)| ≤
      mass y * (zeroCost q + explicitError q y)

theorem analyticEstimates_of_gridFormula (h : GridFormula) : AnalyticEstimates := by
  constructor
  intro q t hq Y hY y hy
  have y0 : 0 < y := by linarith
  exact (h q t hq (hY.trans hy)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (explicitError_anti q hY hy)) (by unfold mass; positivity))

/-- A coarse uniform bound from √Y ≤ √X. This avoids differentiation. -/
theorem mainRatio_large_lower {q n : ℝ} (hq : 0 < q) (hn : q ≤ n) :
    0.424 * q * √q ≤ mainRatio (q * (n * (n + q))) (q * (2 * n ^ 2)) := by
  have n0 := hq.trans_le hn
  let Y := q * (n * (n + q))
  let X := q * (2 * n ^ 2)
  have hy : 0 < Y := by unfold Y; positivity
  have hx : 0 < X := by unfold X; positivity
  have hxy : Y ≤ X := by
    unfold Y X
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ q * n by positivity)]
  have hs : √X ≤ 1.415 * n * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt hq.le]
    unfold X
    linarith only [show 0 ≤ q * n ^ 2 by positivity]
  have hmass : 4 * mass Y + mass X ≤ (4 * Y + X) * (1.415 * n * √q) := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hxy).trans hs) hy.le,
      mul_le_mul_of_nonneg_left hs hx.le]
  change 0.424 * q * √q ≤ mainRatio Y X
  rw [mainRatio, le_div_iff₀ (by unfold mass; positivity : 0 < 2 * (4 * mass Y + mass X))]
  calc
    _ ≤ 0.424 * q * √q * (2 * ((4 * Y + X) * (1.415 * n * √q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by norm_num)) (by positivity)
    _ = 1.19992 * q ^ 3 * n ^ 2 * (6 * n + 4 * q) := by
      unfold Y X
      ring_nf
      rw [Real.sq_sqrt hq.le]
      ring
    _ ≤ 4 * Y ^ 2 - X ^ 2 := by
      unfold Y X
      linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ q ^ 3 * n ^ 2 by positivity),
        show 0 ≤ q ^ 4 * n ^ 2 by positivity]

private theorem log_ten_upper : log 10 ≤ 2.368 := by
  have e := Real.log_le_log (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (10 : ℝ) ≤ 1.037 ^ 64)
  rw [Real.log_pow] at e
  norm_num at e
  linarith only [e, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.037)]

private theorem large_log_bounds {q : ℝ} (hq : 100 ≤ q) :
    10 ≤ √q ∧ 3 ≤ log q ∧ log q ≤ 2.736 + 0.2 * √q := by
  have hq0 : 0 < q := by linarith
  have hs : 10 ≤ √q := le_of_sq_le_sq
    (by rw [Real.sq_sqrt hq0.le]; linarith) (Real.sqrt_nonneg q)
  have e := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6)
    (by linarith : (2 : ℝ) ^ 6 ≤ q)
  rw [Real.log_pow] at e
  norm_num at e
  have u := Real.log_le_sub_one_of_pos (show 0 < √q / 10 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hq0.le] at u
  exact ⟨hs, by linarith only [e, half_log_two],
    by linarith only [u, log_ten_upper]⟩

private theorem large_error {q : ℕ} (hq : 100 ≤ (q : ℝ)) :
    explicitError q ((q : ℝ) ^ 3) ≤ 0.185 := by
  obtain ⟨hs, hl, hu⟩ := large_log_bounds hq
  have q0 : 0 < (q : ℝ) := by linarith
  let u := √(q : ℝ)
  have u0 : 0 < u := by unfold u; positivity
  have u10 : 10 ≤ u := hs
  have h1 : log q ≤ 0.48 * u := by unfold u; linarith
  have h2 := pow_le_pow_left₀ (Real.log_natCast_nonneg q) h1 2
  have h3 := mul_le_mul_of_nonneg_left (log_ratio_le q) (Real.log_natCast_nonneg q)
  have h4 : u ^ 3 ≤ √((q : ℝ) ^ 3) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    unfold u
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt q0.le]
  have h5 : u ^ 6 = (q : ℝ) ^ 3 := by
    unfold u
    rw [show 6 = 2 * 3 by decide, pow_mul, Real.sq_sqrt q0.le]
  have h6 := mul_le_mul_of_nonneg_left u10 u0.le
  have h7 := mul_le_mul_of_nonneg_left u10 (show 0 ≤ u ^ 2 by positivity)
  unfold explicitError
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  refine (add_le_add (show _ ≤ (0.175 : ℝ) from ?_) (show _ ≤ (0.01 : ℝ) from ?_)).trans
    (by norm_num)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1, h2, h3, h4, h6, h7, u10]
  · rw [div_le_iff₀ (by positivity)]
    have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) u10 5
    linarith only [h1, u10, mul_le_mul_of_nonneg_left h8 u0.le, h5]

theorem powerLoss_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    powerLoss y ≤ powerLoss x := by
  unfold powerLoss
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) (by norm_num))

private theorem large_powerLoss {Y : ℝ} (hY : 10 ^ 6 ≤ Y) : powerLoss Y ≤ 0.7125 := by
  apply (powerLoss_anti (by positivity) hY).trans
  unfold powerLoss
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    show (↑(6 : ℕ) : ℝ) * (-(1 : ℝ) / 6) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

theorem large_margin {q n : ℕ} (hq : 100 ≤ q) (hn : q ≤ n) :
    let Y := (q : ℝ) * (n * (n + q) : ℕ)
    let X := (q : ℝ) * (2 * n ^ 2 : ℕ)
    explicitError q Y + powerLoss Y ≤ mainRatio Y X / Nat.totient q - zeroCost q := by
  intro Y X
  have q100 : 100 ≤ (q : ℝ) := by exact_mod_cast hq
  have q0 : 0 < (q : ℝ) := by linarith
  have nq : (q : ℝ) ≤ n := by exact_mod_cast hn
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have φq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have yp : 10 ^ 6 ≤ (q : ℝ) ^ 3 :=
    (show (10 : ℝ) ^ 6 ≤ 100 ^ 3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) q100 3)
  have qy : (q : ℝ) ^ 3 ≤ Y := by
    unfold Y
    push_cast
    rw [pow_succ, sq, mul_comm ((q : ℝ) * q)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul nq (le_add_of_nonneg_left (Nat.cast_nonneg n)) q0.le
        (Nat.cast_nonneg n)) q0.le
  have he := (explicitError_anti q (by linarith : 8 ≤ (q : ℝ) ^ 3) qy).trans (large_error q100)
  have hp := large_powerLoss (yp.trans qy)
  have hm : 0.424 * √(q : ℝ) ≤ mainRatio Y X / Nat.totient q := by
    rw [le_div_iff₀ hφ]
    refine (mul_le_mul_of_nonneg_left φq (show 0 ≤ 0.424 * √(q : ℝ) by positivity)).trans ?_
    unfold Y X
    push_cast
    linarith only [mainRatio_large_lower q0 nq]
  obtain ⟨hs, hl, hu⟩ := large_log_bounds q100
  have hz : (3 - log q) / Nat.totient q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hφ.le
  rw [zeroCost, if_neg (by omega : q ≠ 2)]
  linarith only [he, hp, hm, hs, hu, hz]

/-- A lower envelope valid for every n ≥ 256. It is intentionally a little
weaker than evaluating the exact main ratio at n = 256. -/
def smallRatio (q : ℝ) : ℝ :=
  (4 * q * √q) / (4 * (1 + q / 256) + 2 * 1.415)

theorem mainRatio_small_lower {q n : ℝ} (hq : 0 < q) (hn : 256 ≤ n) :
    smallRatio q ≤ mainRatio (q * (n * (n + q))) (q * (2 * n ^ 2)) := by
  have n0 : 0 < n := by linarith
  let Y := q * (n * (n + q))
  let X := q * (2 * n ^ 2)
  let D := 4 * (1 + q / 256) + 2 * 1.415
  have hy : 0 < Y := by unfold Y; positivity
  have hx : 0 < X := by unfold X; positivity
  have hd : 0 < D := by unfold D; positivity
  have sy : √Y ≤ (n + q / 2) * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hy.le, mul_pow, Real.sq_sqrt hq.le]
    unfold Y
    linarith only [show 0 ≤ q ^ 3 by positivity]
  have sx : √X ≤ 1.415 * (n + q / 2) * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt hq.le]
    unfold X
    linarith only [show 0 ≤ q * n ^ 2 by positivity,
      show 0 ≤ n * q ^ 2 by positivity, show 0 ≤ q ^ 3 by positivity]
  have hmass : 4 * mass Y + mass X ≤ q * n ^ 2 * (n + q / 2) * √q * D := by
    unfold mass
    have e := mul_le_mul_of_nonneg_left hn
      (show 0 ≤ q ^ 2 * n * (n + q / 2) * √q by positivity)
    have a := mul_le_mul_of_nonneg_left sy hy.le
    have b := mul_le_mul_of_nonneg_left sx hx.le
    unfold Y at a
    unfold X at b
    unfold Y X
    unfold D
    linarith only [a, b, e]
  change 4 * q * √q / D ≤ mainRatio Y X
  rw [mainRatio, div_le_div_iff₀ hd (by unfold mass; positivity)]
  calc
    _ ≤ 4 * q * √q * (2 * (q * n ^ 2 * (n + q / 2) * √q * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by norm_num)) (by positivity)
    _ = _ := by
      unfold Y X
      ring_nf
      rw [Real.sq_sqrt hq.le]
      ring

def HigherPowerBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ y : ℝ, 8 ≤ y →
    powerTail q y ≤ mass y * ((2 / 3) * 1.387 +
      (3 / 4) * 3.5 * y ^ (-(1 : ℝ) / 6))

/-- The remaining 98 real inequalities use the lower envelope above. -/
def SmallMargins : Prop :=
  ∀ q : ℕ, 2 ≤ q → q < 100 →
    let Y := (q : ℝ) * (256 * (256 + q))
    explicitError q Y + powerLoss Y ≤ smallRatio q / Nat.totient q - zeroCost q

/-- Exactly 20,041 bounded comparisons without restricting parity. -/
def FiniteComparisons : Prop :=
  ∀ q n : ℕ, 2 ≤ q → q < n → q < 100 → n < 256 → A q n ≤ B q n

theorem numericalEstimates_of_bounds (hp : HigherPowerBound) (hs : SmallMargins)
    (hf : FiniteComparisons) : NumericalEstimates := by
  refine ⟨hp, fun q _ => powerTail_mono q, ?_, hf⟩
  intro q n hq hn hrange Y X
  by_cases large : 100 ≤ q
  · exact large_margin large hn.le
  have n256 : (256 : ℝ) ≤ n := by exact_mod_cast hrange.resolve_left large
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : 0 < (q : ℝ) := by linarith
  let y := (q : ℝ) * (256 * (256 + q))
  have y8 : 8 ≤ y := by
    unfold y
    nlinarith only [q2, sq_nonneg (q : ℝ)]
  have hy : y ≤ Y := by
    unfold y Y
    push_cast
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul n256 (add_le_add n256 le_rfl) (by positivity) (by positivity)) q0.le
  have hm : smallRatio q ≤ mainRatio Y X := by
    unfold Y X
    push_cast
    exact mainRatio_small_lower q0 n256
  exact ((add_le_add (explicitError_anti q y8 hy) (powerLoss_anti (by linarith : 0 < y) hy)).trans
    (hs q hq (by omega))).trans (sub_le_sub
      (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) le_rfl)

theorem comparison_of_grid_bounds
    (hg : GridFormula) (hp : HigherPowerBound) (hs : SmallMargins) (hf : FiniteComparisons)
    {q n : ℕ} (hq : 2 ≤ q) (hn : q < n) : A q n ≤ B q n :=
  comparison_of_forwardEstimates
    ⟨analyticEstimates_of_gridFormula hg, numericalEstimates_of_bounds hp hs hf⟩ hq hn

end
end M149

-- Adapted from Higher.lean

/-!
M149, higher prime powers.

The largest power of a prime up to n is either already accounted for at
ceil(n/2) or gives a carry in the central binomial coefficient. This gives
the sharp elementary Chebyshev bound. The Costa-Pereira inequality
in Mathlib handles the exponents with just the roots of orders 2, 3 and 5.
Abel summation puts back the linear weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace M149
open Finset Real MeasureTheory

private theorem covers_lcm (n m : ℕ) (hn : 2 ≤ n) (hm : m = (n+1)/2) :
    Nat.lcmUpto n ∣ (n.choose m) * Nat.lcmUpto m := by
  have hmn : m ≤ n := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero (Nat.choose_ne_zero hmn) (Nat.lcmUpto_ne_zero m))]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul
    (Nat.choose_ne_zero hmn) (Nat.lcmUpto_ne_zero m),
    Finsupp.add_apply, Nat.factorization_lcmUpto m hp]
  by_cases h : p ^ (p.log n) ≤ m
  · exact (Nat.le_log_of_pow_le hp.one_lt h).trans (Nat.le_add_left _ _)
  have he : 0 < p.log n := by
    by_contra! h0
    rw [show p.log n = 0 by omega, pow_zero] at h
    omega
  have hpow := Nat.pow_log_le_self p (by omega : n ≠ 0)
  have hk : p.log n - 1 ≤ p.log m := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hh := Nat.mul_le_mul_left (p ^ (p.log n - 1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel he] at hh
    omega
  have hb : 0 < (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp hmn (Nat.lt_succ_self _), Finset.card_pos]
    refine ⟨p.log n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨he, Nat.lt_succ_self _⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega : m < p^(p.log n)),
      Nat.mod_eq_of_lt (by omega : n-m < p^(p.log n))]
    omega
  omega

theorem lcmUpto_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · let m := (n+1)/2
      have hmn : m < n := by unfold m; omega
      have hb : n.choose m ≤ 2 ^ (n-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
          Nat.choose_succ_le_two_pow (n-1) m
      calc
        _ ≤ (n.choose m) * Nat.lcmUpto m :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos hmn.le) (Nat.lcmUpto_pos _))
            (covers_lcm n m hn rfl)
        _ ≤ 2^(n-1) * 4^m := Nat.mul_le_mul hb (ih m hmn)
        _ ≤ 4^n := by
          rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        simp [Nat.lcmUpto]

theorem psi_sharp {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ 1.387 * x := by
  have hlog : Real.log 4 ≤ 1.387 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hp : (0 : ℝ) < ↑(Nat.lcmUpto ⌊x⌋₊) := by exact_mod_cast Nat.lcmUpto_pos _
  refine (Real.log_le_log hp (Nat.cast_le.mpr (lcmUpto_le_four_pow _))).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_comm]
  exact mul_le_mul hlog (Nat.floor_le hx) (Nat.cast_nonneg _) (by norm_num)

/-- A bound for the unsmoothed contribution of all nonprime prime powers. -/
theorem psi_minus_theta {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      1.387 * x ^ (1 / 2 : ℝ) + 3.5 * x ^ (1 / 3 : ℝ) := by
  by_cases hx1 : x ≤ 1
  · rw [Chebyshev.psi_eq_zero_of_le_one hx1, Chebyshev.theta_eq_zero_of_le_one hx1, sub_zero]
    positivity
  have hdecr : x ^ ((5 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hx1).le (by norm_num)
  rw [one_div, one_div]
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,
    psi_sharp (Real.rpow_nonneg hx ((2 : ℝ)⁻¹)),
    psi_sharp (Real.rpow_nonneg hx ((3 : ℝ)⁻¹)),
    psi_sharp (Real.rpow_nonneg hx ((5 : ℝ)⁻¹)), hdecr,
    Real.rpow_nonneg hx ((3 : ℝ)⁻¹)]

def nonprimeWeight (n : ℕ) : ℝ :=
  if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0

theorem nonprimeWeight_sum (x : ℝ) :
    ∑ i ∈ Finset.Icc 0 ⌊x⌋₊, nonprimeWeight i =
      Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Ioc 0 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert (by simp : 0 ∉ Finset.Ioc 0 ⌊x⌋₊)]
  simp [nonprimeWeight]

theorem powerTail_le_weight (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    powerTail q y ≤ ∑ i ∈ Finset.Icc 0 ⌊y⌋₊, (y - i) * nonprimeWeight i := by
  let S : Finset (Σ _ : ℕ, ℕ) := ((Icc 2 ⌊y⌋₊).filter Nat.Prime).sigma fun p =>
    (Icc 2 ⌊y⌋₊).filter (fun k => p ^ k ≡ 1 [MOD q])
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 ^ x.2
  let T := S.filter fun x => f x ≤ ⌊y⌋₊
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    max (y - (x.1 : ℝ)^x.2) 0 * Real.log (x.1 : ℝ)
  let W := fun i : ℕ => (y - (i : ℝ)) * nonprimeWeight i
  have hs (x) (hx : x ∈ T) : x.1.Prime ∧ 2 ≤ x.2 ∧ f x ≤ ⌊y⌋₊ := by
    simp only [T, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hx
    exact ⟨hx.1.1.2, hx.1.2.1.1, hx.2⟩
  have hi : Set.InjOn f (↑T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,k⟩ hp ⟨a,b⟩ ha h
    obtain ⟨hp',hk,_⟩ := hs _ hp
    obtain ⟨ha',hb,_⟩ := hs _ ha
    change 2 ≤ k at hk
    change 2 ≤ b at hb
    obtain ⟨rfl,rfl⟩ := Nat.Prime.pow_inj' (show p.Prime from hp')
      (show a.Prime from ha') (by omega : k ≠ 0) (by omega : b ≠ 0) h
    rfl
  have hsub : T.image f ⊆ Icc 0 ⌊y⌋₊ := by
    intro i hi'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi'
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (hs _ hx).2.2⟩
  unfold powerTail
  rw [Finset.sum_sigma']
  calc
    _ = ∑ x ∈ T, w x := by
      symm
      change ∑ x ∈ T, w x = ∑ x ∈ S, w x
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      have hbad : ¬ f x ≤ ⌊y⌋₊ := fun he => hnot (Finset.mem_filter.mpr ⟨hx,he⟩)
      have hlt : y < ↑(f x) := lt_of_not_ge (fun he => hbad (Nat.le_floor he))
      unfold f at hlt
      rw [Nat.cast_pow] at hlt
      unfold w
      rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_mul]
    _ = ∑ i ∈ T.image f, W i := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hp,hk,hle⟩ := hs _ hx
      have hyx : (f x : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hle
      unfold f at hyx
      rw [Nat.cast_pow] at hyx
      unfold W f nonprimeWeight w
      rw [if_pos (Nat.Prime.not_prime_pow hk), ArithmeticFunction.vonMangoldt_apply_pow
        (by omega : x.2 ≠ 0), ArithmeticFunction.vonMangoldt_apply_prime hp,
        Nat.cast_pow, max_eq_left (sub_nonneg.mpr hyx)]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi' _ => ?_
      refine mul_nonneg (sub_nonneg.mpr ((Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hi').2)) ?_
      unfold nonprimeWeight
      split
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl

theorem powerTail_le_integral (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    powerTail q y ≤ ∫ t in (0 : ℝ)..y, Chebyshev.psi t - Chebyshev.theta t := by
  let f := fun t : ℝ => y - t
  have hd (t : ℝ) : HasDerivAt f (-1) t := by
    simpa [f] using (hasDerivAt_id' t).const_sub y
  have he : deriv f = (fun _ : ℝ => (-1 : ℝ)) := funext fun t => (hd t).deriv
  have hi : IntegrableOn (deriv f) (Set.Icc (0 : ℝ) y) := by
    rw [he]
    exact continuous_const.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul nonprimeWeight (f := f) hy
    (fun t _ => (hd t).differentiableAt) hi
  rw [he] at h
  refine (powerTail_le_weight q hy).trans_eq ?_
  rw [intervalIntegral.integral_of_le hy]
  simpa only [f, sub_self, zero_mul, zero_sub, neg_one_mul, nonprimeWeight_sum,
    MeasureTheory.integral_neg, neg_neg] using h

theorem higherPowerBound : HigherPowerBound := by
  intro q _ y hy
  have hp : 0 < y := by linarith
  have h1 : IntervalIntegrable (fun x : ℝ => 1.387 * x ^ (1 / 2 : ℝ)) volume 0 y :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => 3.5 * x ^ (1 / 3 : ℝ)) volume 0 y :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3))).intervalIntegrable _ _
  refine (powerTail_le_integral q hp.le).trans ?_
  calc
    _ ≤ ∫ t in (0 : ℝ)..y, 1.387 * t ^ (1 / 2 : ℝ) + 3.5 * t ^ (1 / 3 : ℝ) :=
      intervalIntegral.integral_mono_on hp.le
        (Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable)
        (h1.add h2) (fun _ ht => psi_minus_theta ht.1)
    _ = _ := by
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num : (-1 : ℝ) < 1 / 2)),
        integral_rpow (.inl (by norm_num : (-1 : ℝ) < 1 / 3)),
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0),
        Real.zero_rpow (by norm_num : (1 / 3 : ℝ) + 1 ≠ 0), mass, Real.sqrt_eq_rpow]
      have hfour : y ^ ((1 / 3 : ℝ) + 1) = y ^ ((1 / 2 : ℝ) + 1) * y ^ (-(1 : ℝ)/6) := by
        rw [← Real.rpow_add hp]
        norm_num
      rw [hfour, Real.rpow_add hp (1/2) 1, Real.rpow_one]
      ring


end M149
end

-- Adapted from SmallMargins.lean

/-!
The 98 inequalities left by the n ≥ 256 reduction. On each interval of
moduli we use rational lower bounds r ≤ √q and s ≤ (65536 q)^(1/6),
and a rational upper bound u on log q. All certificate comparisons are
ordinary real inequalities proved by normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace M149
noncomputable section
open Real

private theorem log2_low : (0.693 : ℝ) ≤ log 2 := by
  linarith only [Real.log_two_gt_d9]

private theorem log2_high : log 2 ≤ 0.694 := by
  linarith only [Real.log_two_lt_d9]

private theorem log_near_power (q k : ℕ) {b u : ℝ}
    (hq : 0 < (q : ℝ)) (hb : (q : ℝ) ≤ b)
    (hu : k * (0.694 : ℝ) + b / 2 ^ k - 1 ≤ u) : log q ≤ u := by
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < (q : ℝ) / 2 ^ k by positivity)
  rw [Real.log_div hq.ne' (by positivity), Real.log_pow] at hh
  linarith only [hh, hu, mul_le_mul_of_nonneg_left log2_high (Nat.cast_nonneg k),
    div_le_div_of_nonneg_right hb (show 0 ≤ (2 : ℝ) ^ k by positivity)]

private def threshold (q : ℕ) : ℝ := (q : ℝ) * (256 * (256 + q))

private theorem log_threshold (q : ℕ) {b u : ℝ}
    (hq : 0 < (q : ℝ)) (hb : (q : ℝ) ≤ b) (hu : log q ≤ u) :
    log (threshold q) ≤ u + 16 * 0.694 + b / 256 := by
  have h8 : log 256 ≤ 8 * 0.694 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
    linarith only [log2_high]
  have z := Real.log_le_sub_one_of_pos (show 0 < (256 + (q : ℝ)) / 256 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at z
  unfold threshold
  rw [Real.log_mul hq.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
  linarith only [hb, hu, z, h8]

private def eBound (a b r s u : ℝ) : ℝ :=
  (7 + 3 * u + (1 + u / 0.693) * (u + 16 * 0.694 + b / 256)) / (256 * r) +
    (26 + u) / (65536 * a) + (0.555 + 1.575 / s)

private def mBound (b r : ℝ) : ℝ := 4 * r / (6.83 + b / 64)

private theorem cost_bound (q : ℕ) {a b r s u : ℝ}
    (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b) (hl : log q ≤ u)
    (a1 : 1 ≤ a) (r0 : 0 < r) (s0 : 0 < s) (hr : r ^ 2 ≤ a)
    (hs : s ^ 6 ≤ 65536 * a) :
    explicitError q (threshold q) + powerLoss (threshold q) ≤ eBound a b r s u := by
  have a0 : 0 < a := by linarith
  have hq : 0 < (q : ℝ) := a0.trans_le ha
  have b0 := hq.trans_le hb
  have ht : 65536 * a ≤ threshold q := by
    unfold threshold
    linarith only [ha, sq_nonneg (q : ℝ)]
  have t1 : 1 ≤ threshold q := by linarith
  have hroot : 256 * r ≤ √(threshold q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by linarith)]
    linarith only [hr, ht]
  have hlog := Real.log_natCast_nonneg q
  have hu := hlog.trans hl
  have hquot : log q / log 2 ≤ u / 0.693 :=
    (div_le_div_of_nonneg_left hlog (by norm_num) log2_low).trans
      (div_le_div_of_nonneg_right hl (by norm_num))
  have hprod := mul_le_mul (add_le_add (le_refl (1 : ℝ)) hquot)
    (log_threshold q hq hb hl) (Real.log_nonneg t1) (by positivity)
  have he : explicitError q (threshold q) ≤
      (7 + 3 * u + (1 + u / 0.693) * (u + 16 * 0.694 + b / 256)) / (256 * r) +
      (26 + u) / (65536 * a) := by
    unfold explicitError
    apply add_le_add
    · exact (div_le_div_of_nonneg_right
        (add_le_add (add_le_add (le_refl (7 : ℝ)) (mul_le_mul_of_nonneg_left hl
          (show (0 : ℝ) ≤ 3 by norm_num))) hprod) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hroot)
    · exact (div_le_div_of_nonneg_right (add_le_add (le_refl (26 : ℝ)) hl)
        (by linarith : 0 ≤ threshold q)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ht)
  have hp : powerLoss (threshold q) ≤ 0.555 + 1.575 / s := by
    refine (powerLoss_anti (by positivity) (hs.trans ht)).trans ?_
    unfold powerLoss
    rw [← Real.rpow_natCast_mul s0.le,
      show (↑(6 : ℕ) : ℝ) * (-(1 : ℝ) / 6) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
  exact add_le_add he hp

private theorem ratio_bound (q : ℕ) {a b r : ℝ}
    (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b)
    (a1 : 1 ≤ a) (r0 : 0 < r) (hr : r ^ 2 ≤ a) :
    mBound b r * q ≤ smallRatio q := by
  have hq : 0 < (q : ℝ) := by linarith
  have hs : r ≤ √(q : ℝ) :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hq.le]; exact hr.trans ha) (by positivity)
  unfold mBound smallRatio
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity)
    (show 0 < 4 * (1 + (q : ℝ) / 256) + 2 * 1.415 by positivity)
    (show 4 * (1 + (q : ℝ) / 256) + 2 * 1.415 ≤ 6.83 + b / 64 by linarith)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hq.le]

private def IntervalCertificate (a b r s u : ℝ) : Prop :=
  1 ≤ a ∧ 0 < r ∧ 0 < s ∧ r ^ 2 ≤ a ∧ s ^ 6 ≤ 65536 * a ∧
  0 ≤ eBound a b r s u + u - 1.414 ∧
  ∀ x : ℝ, a ≤ x → x ≤ b →
    (eBound a b r s u + u - 1.414) * (x - 1) + 3 - u ≤ mBound b r * x

private def MarginAt (q : ℕ) : Prop :=
  explicitError q (threshold q) + powerLoss (threshold q) ≤
    smallRatio q / Nat.totient q - zeroCost q

private theorem from_interval {q : ℕ} {a b r s u : ℝ} (h : IntervalCertificate a b r s u)
    (hq : 3 ≤ q) (ha : a ≤ (q : ℝ)) (hb : (q : ℝ) ≤ b) (hl : log q ≤ u) :
    MarginAt q := by
  obtain ⟨a1, r0, s0, hr, hs, hpos, hx⟩ := h
  have he := cost_bound q ha hb hl a1 r0 s0 hr hs
  have hm := ratio_bound q ha hb a1 r0 hr
  have hp : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hlo : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr (by omega))
  have hhi : (Nat.totient q : ℝ) ≤ q - (1 : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Nat.totient q + 1 ≤ q from Nat.totient_lt q (by omega))
  unfold MarginAt
  rw [zeroCost, if_neg (by omega : q ≠ 2), le_sub_iff_add_le, le_div_iff₀ hp]
  have hcancel := div_mul_cancel₀ (3 - log q) hp.ne'
  linarith only [mul_le_mul_of_nonneg_right he hp.le,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hlo),
    mul_le_mul_of_nonneg_left hhi hpos, hx q ha hb, hcancel, hm]

private theorem at_two : MarginAt 2 := by
  have he := cost_bound 2 (a := 2) (b := 2) (r := 1.41) (s := 7) (u := 0.694)
    (by norm_num) (by norm_num) (by simpa using log2_high) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := ratio_bound 2 (a := 2) (b := 2) (r := 1.41)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold MarginAt
  rw [zeroCost, if_pos rfl, Nat.totient_two, Nat.cast_one, div_one]
  refine he.trans (le_sub_iff_add_le.mpr (le_trans ?_ hm))
  norm_num [mBound, eBound]

private theorem cert3 : IntervalCertificate 3 3 1.73 7.62 1.099 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert4 : IntervalCertificate 4 5 2 7.99 1.638 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert6 : IntervalCertificate 6 7 2.44 8.55 1.957 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert8 : IntervalCertificate 8 9 2.82 8.97 2.207 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert10 : IntervalCertificate 10 11 3.16 9.31 2.457 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert12 : IntervalCertificate 12 14 3.46 9.6 2.651 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert15 : IntervalCertificate 15 18 3.87 9.97 2.901 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert19 : IntervalCertificate 19 22 4.35 10.37 3.151 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert23 : IntervalCertificate 23 28 4.79 10.7 3.345 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert29 : IntervalCertificate 29 37 5.38 11.12 3.62625 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert38 : IntervalCertificate 38 51 6.16 11.64 3.960875 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert52 : IntervalCertificate 52 74 7.21 12.26 4.32025 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

private theorem cert75 : IntervalCertificate 75 99 8.66 13.03 4.6314375 := by
  norm_num [IntervalCertificate, eBound, mBound]
  <;> intro x ha hb
  <;> linarith

/-- The full small-modulus numerical certificate, including q = 2. -/
theorem smallMargins_proved : SmallMargins := by
  intro q hq hq'
  change MarginAt q
  by_cases q2 : q = 2
  · subst q
    exact at_two
  have h3 : 3 ≤ q := by omega
  have q0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases top3 : q ≤ 3
  · have hb : (q : ℝ) ≤ 3 := by exact_mod_cast top3
    refine from_interval cert3 h3 (by exact_mod_cast (show 3 ≤ q by omega)) hb ?_
    have q3 : q = 3 := by omega
    rw [q3, Nat.cast_ofNat]
    linarith only [Real.log_three_lt_d9]
  by_cases h5 : q ≤ 5
  · have hb : (q : ℝ) ≤ 5 := by exact_mod_cast h5
    refine from_interval cert4 h3 (by exact_mod_cast (show 4 ≤ q by omega)) hb ?_
    exact log_near_power q 2 q0 hb (by norm_num)
  by_cases h7 : q ≤ 7
  · have hb : (q : ℝ) ≤ 7 := by exact_mod_cast h7
    refine from_interval cert6 h3 (by exact_mod_cast (show 6 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h9 : q ≤ 9
  · have hb : (q : ℝ) ≤ 9 := by exact_mod_cast h9
    refine from_interval cert8 h3 (by exact_mod_cast (show 8 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h11 : q ≤ 11
  · have hb : (q : ℝ) ≤ 11 := by exact_mod_cast h11
    refine from_interval cert10 h3 (by exact_mod_cast (show 10 ≤ q by omega)) hb ?_
    exact log_near_power q 3 q0 hb (by norm_num)
  by_cases h14 : q ≤ 14
  · have hb : (q : ℝ) ≤ 14 := by exact_mod_cast h14
    refine from_interval cert12 h3 (by exact_mod_cast (show 12 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h18 : q ≤ 18
  · have hb : (q : ℝ) ≤ 18 := by exact_mod_cast h18
    refine from_interval cert15 h3 (by exact_mod_cast (show 15 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h22 : q ≤ 22
  · have hb : (q : ℝ) ≤ 22 := by exact_mod_cast h22
    refine from_interval cert19 h3 (by exact_mod_cast (show 19 ≤ q by omega)) hb ?_
    exact log_near_power q 4 q0 hb (by norm_num)
  by_cases h28 : q ≤ 28
  · have hb : (q : ℝ) ≤ 28 := by exact_mod_cast h28
    refine from_interval cert23 h3 (by exact_mod_cast (show 23 ≤ q by omega)) hb ?_
    exact log_near_power q 5 q0 hb (by norm_num)
  by_cases h37 : q ≤ 37
  · have hb : (q : ℝ) ≤ 37 := by exact_mod_cast h37
    refine from_interval cert29 h3 (by exact_mod_cast (show 29 ≤ q by omega)) hb ?_
    exact log_near_power q 5 q0 hb (by norm_num)
  by_cases h51 : q ≤ 51
  · have hb : (q : ℝ) ≤ 51 := by exact_mod_cast h51
    refine from_interval cert38 h3 (by exact_mod_cast (show 38 ≤ q by omega)) hb ?_
    exact log_near_power q 6 q0 hb (by norm_num)
  by_cases h74 : q ≤ 74
  · have hb : (q : ℝ) ≤ 74 := by exact_mod_cast h74
    refine from_interval cert52 h3 (by exact_mod_cast (show 52 ≤ q by omega)) hb ?_
    exact log_near_power q 6 q0 hb (by norm_num)
  by_cases h99 : q ≤ 99
  · have hb : (q : ℝ) ≤ 99 := by exact_mod_cast h99
    refine from_interval cert75 h3 (by exact_mod_cast (show 75 ≤ q by omega)) hb ?_
    exact log_near_power q 7 q0 hb (by norm_num)
  omega

theorem comparison_of_remaining_bounds
    (hg : GridFormula) (hp : HigherPowerBound) (hf : FiniteComparisons)
    {q n : ℕ} (hq : 2 ≤ q) (hn : q < n) : A q n ≤ B q n :=
  comparison_of_grid_bounds hg hp smallMargins_proved hf hq hn

end
end M149
