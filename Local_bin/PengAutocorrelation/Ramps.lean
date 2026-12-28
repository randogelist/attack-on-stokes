import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite transport estimates for Peng's positive shifts

In the transport argument a source mass is carried to the normalized
three-halves powers of the target sequence. A strip is the region
`k ≤ x + y ≤ k + 1`. Its tiles are cut by source cells, target cells and
the two signs of each unit separation bin. The strip estimates below
use only finite sums and nonnegative real arithmetic.

See `explore-audit/young_reference.py` for the mathematical argument,
the separate integer reference certificate and its exact checker.
-/

noncomputable section
namespace Peng.Ramps
open Finset

/-- Finite Hölder with the local inequality stated in cubed form. -/
theorem sum_cubes_le {ι : Type*} (s : Finset ι) (I A B : ι → ℝ)
    (hi : ∀ i ∈ s, 0 ≤ I i) (ha : ∀ i ∈ s, 0 ≤ A i)
    (hb : ∀ i ∈ s, 0 ≤ B i)
    (hc : ∀ i ∈ s, I i ^ 3 ≤ A i * B i ^ 2) :
    (∑ i ∈ s, I i) ^ 3 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, B i) ^ 2 := by
  let T (i : ι) := Real.sqrt (I i * A i)
  have ht (i : ι) (h : i ∈ s) : T i ^ 2 = I i * A i :=
    Real.sq_sqrt (mul_nonneg (hi i h) (ha i h))
  have h₁ : (∑ i ∈ s, I i) ^ 2 ≤ (∑ i ∈ s, B i) * ∑ i ∈ s, T i := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hb (fun _ _ => Real.sqrt_nonneg _) ?_
    intro i h
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (hb i h) (Real.sqrt_nonneg _))
    rw [mul_pow, ht i h]
    calc
      (I i ^ 2) ^ 2 = I i * I i ^ 3 := by ring
      _ ≤ I i * (A i * B i ^ 2) := mul_le_mul_of_nonneg_left (hc i h) (hi i h)
      _ = _ := by ring
  have h₂ : (∑ i ∈ s, T i) ^ 2 ≤ (∑ i ∈ s, I i) * ∑ i ∈ s, A i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul s hi ha fun i h => (ht i h).le
  rcases (sum_nonneg hi).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sum_nonneg ha) (sq_nonneg _)
  apply le_of_mul_le_mul_of_pos_left _ h
  calc
    _ = ((∑ i ∈ s, I i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, B i) * ∑ i ∈ s, T i) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (∑ i ∈ s, B i) ^ 2 * (∑ i ∈ s, T i) ^ 2 := by rw [mul_pow]
    _ ≤ (∑ i ∈ s, B i) ^ 2 * ((∑ i ∈ s, I i) * ∑ i ∈ s, A i) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- The nonnegative data of one tile. The two slopes describe the
increasing affine maps on its first and second coordinates. -/
structure Tile where
  area : ℝ
  slope₁ : ℝ
  slope₂ : ℝ
  source₁ : ℝ
  source₂ : ℝ
  target₁ : ℝ
  target₂ : ℝ
  shift : ℝ
  area_nn : 0 ≤ area
  slope₁_nn : 0 ≤ slope₁
  slope₂_nn : 0 ≤ slope₂
  target₁_nn : 0 ≤ target₁
  target₂_nn : 0 ≤ target₂
  shift_nn : 0 ≤ shift

namespace Tile

/-- Each source density equals the target mass density times the slope. -/
def Carries (w : Tile) (R : ℝ) : Prop :=
  w.target₁ ^ 3 * w.slope₁ ^ 2 = R ^ 2 * w.source₁ ^ 2 ∧
  w.target₂ ^ 3 * w.slope₂ ^ 2 = R ^ 2 * w.source₂ ^ 2

def transported (w : Tile) :=
  w.area * w.target₁ * w.target₂ * w.shift ^ 2 * w.slope₁ * w.slope₂

def reference (w : Tile) := w.area * (w.source₁ * w.source₂) ^ 2

def separation (w : Tile) := w.area * w.shift ^ 3 * (w.slope₁ + w.slope₂) / 2

theorem transported_nn (w : Tile) : 0 ≤ w.transported :=
  mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg w.area_nn w.target₁_nn) w.target₂_nn)
    (sq_nonneg _)) w.slope₁_nn) w.slope₂_nn

theorem reference_nn (w : Tile) : 0 ≤ w.reference :=
  mul_nonneg w.area_nn (sq_nonneg _)

theorem separation_nn (w : Tile) : 0 ≤ w.separation :=
  div_nonneg (mul_nonneg (mul_nonneg w.area_nn (pow_nonneg w.shift_nn 3))
    (add_nonneg w.slope₁_nn w.slope₂_nn)) (by norm_num)

/-- Two density identities and AM–GM for the slopes. -/
theorem cubic {w : Tile} {R : ℝ} (h : w.Carries R) :
    w.transported ^ 3 ≤ R ^ 4 * w.reference * w.separation ^ 2 := by
  have he : w.slope₁ * w.slope₂ ≤ ((w.slope₁ + w.slope₂) / 2) ^ 2 := by
    linarith only [sq_nonneg (w.slope₁ - w.slope₂)]
  calc
    _ = w.area ^ 3 * w.shift ^ 6 *
        (w.target₁ ^ 3 * w.slope₁ ^ 2) * (w.target₂ ^ 3 * w.slope₂ ^ 2) *
        (w.slope₁ * w.slope₂) := by unfold transported; ring
    _ = R ^ 4 * w.reference * (w.area * w.shift ^ 3) ^ 2 *
        (w.slope₁ * w.slope₂) := by rw [h.1, h.2]; unfold reference; ring
    _ ≤ R ^ 4 * w.reference * (w.area * w.shift ^ 3) ^ 2 *
        ((w.slope₁ + w.slope₂) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left he
        (mul_nonneg (mul_nonneg (by positivity) w.reference_nn) (sq_nonneg _))
    _ = _ := by unfold separation; ring

end Tile

/-- One complete strip of the transport. -/
theorem strip_ineq {ι : Type*} (s : Finset ι) (w : ι → Tile)
    {R Q D S : ℝ} (hQ : 0 < Q)
    (hw : ∀ i ∈ s, (w i).Carries R)
    (ha : 2 * Q ^ 4 * (∑ i ∈ s, (w i).reference) ≤ D ^ 3)
    (hb : (∑ i ∈ s, (w i).separation) ≤ S) :
    2 * Q ^ 4 * (∑ i ∈ s, (w i).transported) ^ 3 ≤ R ^ 4 * D ^ 3 * S ^ 2 := by
  have hm := sum_cubes_le s (fun i => (w i).transported)
    (fun i => R ^ 4 * (w i).reference) (fun i => (w i).separation)
    (fun i _ => (w i).transported_nn)
    (fun i _ => mul_nonneg (by positivity) (w i).reference_nn)
    (fun i _ => (w i).separation_nn) (fun i h => Tile.cubic (hw i h))
  rw [← mul_sum] at hm
  have ha₀ : 0 ≤ ∑ i ∈ s, (w i).reference := sum_nonneg fun i _ => (w i).reference_nn
  have hb₀ : 0 ≤ ∑ i ∈ s, (w i).separation := sum_nonneg fun i _ => (w i).separation_nn
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * Q ^ 4)
    _ = R ^ 4 * (2 * Q ^ 4 * (∑ i ∈ s, (w i).reference)) *
        (∑ i ∈ s, (w i).separation) ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity))
      (pow_le_pow_left₀ hb₀ hb 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (le_trans (by positivity) ha))

/-- Add the strip estimates using one more finite Hölder inequality.
Only the sum of the reference certificate entries enters the bound. -/
theorem sum_strips {κ ι : Type*} (s : Finset κ) (pieces : κ → Finset ι)
    (w : κ → ι → Tile) (D : κ → ℝ) {R Q S : ℝ} (hQ : 0 < Q) (hS : 0 ≤ S)
    (hD : ∀ k ∈ s, 0 ≤ D k)
    (hw : ∀ k ∈ s, ∀ i ∈ pieces k, (w k i).Carries R)
    (ha : ∀ k ∈ s, 2 * Q ^ 4 * (∑ i ∈ pieces k, (w k i).reference) ≤ D k ^ 3)
    (hb : ∀ k ∈ s, (∑ i ∈ pieces k, (w k i).separation) ≤ S)
    (hc : 2 * S ≤ ∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported) :
    16 * Q ^ 4 * S ≤ R ^ 4 * (∑ k ∈ s, D k) ^ 3 := by
  let I (k : κ) := ∑ i ∈ pieces k, (w k i).transported
  let C := R ^ 4 * S ^ 2 / (2 * Q ^ 4)
  have hc₀ : 0 ≤ C := by unfold C; positivity
  have hc₁ (k : κ) (hk : k ∈ s) : I k ^ 3 ≤ C * D k * D k ^ 2 := by
    have hu := strip_ineq (pieces k) (w k) hQ (hw k hk) (ha k hk) (hb k hk)
    calc
      I k ^ 3 ≤ R ^ 4 * D k ^ 3 * S ^ 2 / (2 * Q ^ 4) :=
        (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hu)
      _ = _ := by unfold C; ring
  have h := sum_cubes_le s I (fun k => C * D k) D
    (fun k _ => sum_nonneg fun i _ => (w k i).transported_nn)
    (fun k hk => mul_nonneg hc₀ (hD k hk)) hD hc₁
  rw [← mul_sum] at h
  have hpow : (2 * S) ^ 3 ≤ C * (∑ k ∈ s, D k) * (∑ k ∈ s, D k) ^ 2 :=
    le_trans (pow_le_pow_left₀ (by positivity) hc 3) h
  rcases hS.eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (sum_nonneg hD) _)
  apply le_of_mul_le_mul_of_pos_right _ (pow_pos hp 2)
  calc
    _ = (2 * S) ^ 3 * (2 * Q ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 2 * Q ^ 4)
    _ = _ := by unfold C; field_simp

/-- Transferring the coefficient to the cubic moment. The area identities
are explicit hypotheses here. They are separate from the local arithmetic. -/
theorem positive_shifts_of_tiles {κ ι : Type*} (s : Finset κ)
    (pieces : κ → Finset ι) (w : κ → ι → Tile) (D : κ → ℝ)
    (M : ℕ) (T : ℕ → ℝ) {R Q : ℝ} (hQ : 0 < Q)
    (hT : ∀ i : ℕ, 0 ≤ T i) (hdec : ∀ i < M, T (i+1) ≤ T i)
    (hD : ∀ k ∈ s, 0 ≤ D k)
    (href : 1000000 * (∑ k ∈ s, D k) ^ 3 ≤ 324761 * 16 * Q ^ 4)
    (hw : ∀ k ∈ s, ∀ i ∈ pieces k, (w k i).Carries R)
    (ha : ∀ k ∈ s, 2 * Q ^ 4 * (∑ i ∈ pieces k, (w k i).reference) ≤ D k ^ 3)
    (hb : ∀ k ∈ s, (∑ i ∈ pieces k, (w k i).separation) ≤ ∑ n ∈ range M, T (n+1) ^ 3)
    (hc : (∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported) =
      ∑ n ∈ range M, (T n + T (n+1)) * T (n+1) ^ 2) :
    (∑ n ∈ range M, T (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * R ^ 4 := by
  have hlow : 2 * (∑ n ∈ range M, T (n+1) ^ 3) ≤
      ∑ k ∈ s, ∑ i ∈ pieces k, (w k i).transported := by
    rw [hc, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have h := mul_le_mul_of_nonneg_right (hdec n (mem_range.mp hn)) (sq_nonneg (T (n+1)))
    linarith only [h]
  have h := sum_strips s pieces w D hQ
    (sum_nonneg fun n _ => pow_nonneg (hT (n+1)) 3) hD hw ha hb hlow
  apply le_of_mul_le_mul_of_pos_left _ (by positivity : 0 < 16 * Q ^ 4)
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left href (by positivity : 0 ≤ R ^ 4)]


/-! ## The one-dimensional area calculation

At a corner (X,Y), put q = s-X-Y and δ = V(Y)-U(X)-n. The two
coordinates have slopes a,b. The slice x+y=s, x≥X, y≥Y, V(y)-U(x)≥n
has length max(0,min(q,(bq+δ)/(a+b))). The formulas below use only
the two breaks of this length. -/

/-- Positive part of a real number. -/
def ramp (q : ℝ) : ℝ := max 0 q

def wedge (a b δ q : ℝ) : ℝ :=
  max 0 (min q ((b*q+δ)/(a+b)))

/-- Slice formula for a corner above the line. -/
theorem wedge_pos {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ δ) (q : ℝ) :
    wedge a b δ q = ramp q - ramp (a*q-δ)/(a+b) := by
  have hp := add_pos ha hb
  unfold wedge ramp
  rcases le_total q 0 with h | h
  · have h₀ : a*q-δ ≤ 0 := sub_nonpos.mpr
      (le_trans (mul_nonpos_of_nonneg_of_nonpos ha.le h) hd)
    rw [max_eq_left (le_trans (min_le_left _ _) h), max_eq_left h,
      max_eq_left h₀, zero_div, sub_zero]
  rw [max_eq_right h]
  rcases le_total (a*q-δ) 0 with h₀ | h₀
  · have ht : q ≤ (b*q+δ)/(a+b) := (le_div_iff₀ hp).mpr (by linarith only [h₀])
    rw [min_eq_left ht, max_eq_right h, max_eq_left h₀, zero_div, sub_zero]
  · have ht : (b*q+δ)/(a+b) ≤ q := (div_le_iff₀ hp).mpr (by linarith only [h₀])
    rw [min_eq_right ht, max_eq_right (by positivity : 0 ≤ (b*q+δ)/(a+b)),
      max_eq_right h₀]
    field_simp
    ring

/-- Slice formula for a corner below the line. -/
theorem wedge_neg {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : δ ≤ 0) (q : ℝ) :
    wedge a b δ q = ramp (b*q+δ)/(a+b) := by
  have hp := add_pos ha hb
  unfold wedge ramp
  rcases le_total (b*q+δ) 0 with h | h
  · have h₁ := div_nonpos_of_nonpos_of_nonneg h hp.le
    rw [max_eq_left (le_trans (min_le_right _ _) h₁), max_eq_left h, zero_div]
  · have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith only [hd,h] : 0 ≤ b*q) hb
    have ht : (b*q+δ)/(a+b) ≤ q := (div_le_iff₀ hp).mpr
      (by linarith only [hd,mul_nonneg ha.le hq])
    rw [min_eq_right ht, max_eq_right (div_nonneg h hp.le), max_eq_right h]

/-- A primitive of the piecewise-linear slice length, zero below the corner. -/
def wedgeArea (a b δ q : ℝ) : ℝ :=
  if 0 ≤ δ then
    ramp q ^ 2 / 2 - ramp (a*q-δ) ^ 2 / (2*a*(a+b))
  else
    ramp (b*q+δ) ^ 2 / (2*b*(a+b))

theorem wedgeArea_vanish {a b δ q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : q ≤ 0) : wedgeArea a b δ q = 0 := by
  unfold wedgeArea ramp
  split
  · rename_i h
    rw [max_eq_left hq, max_eq_left (by
       linarith only [h,mul_nonpos_of_nonneg_of_nonpos ha.le hq] : a*q-δ ≤ 0)]
    simp
  · rename_i h
    rw [max_eq_left (by
       linarith only [h,mul_nonpos_of_nonneg_of_nonpos hb.le hq] : b*q+δ ≤ 0)]
    simp

/-- Trapezoidal area for the primitive of a single ramp on an unsplit interval. -/
theorem ramp_square {x y : ℝ} (h : x ≤ y) (cut : y ≤ 0 ∨ 0 ≤ x) :
    ramp y ^ 2 - ramp x ^ 2 = (y-x)*(ramp x + ramp y) := by
  unfold ramp
  rcases cut with h₁|h₁
  · rw [max_eq_left h₁, max_eq_left (h.trans h₁)]
    ring
  · rw [max_eq_right h₁, max_eq_right (h₁.trans h)]
    ring

/-- On every piece between breaks the primitive difference is the exact
trapezoidal area, including subintervals ending exactly at a break. -/
theorem wedgeArea_piece {a b δ x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : x ≤ y)
    (c₀ : y ≤ 0 ∨ 0 ≤ x) (c₁ : a*y-δ ≤ 0 ∨ 0 ≤ a*x-δ)
    (c₂ : b*y+δ ≤ 0 ∨ 0 ≤ b*x+δ) :
    2 * (wedgeArea a b δ y - wedgeArea a b δ x) =
      (y-x)*(wedge a b δ x + wedge a b δ y) := by
  have hp := add_pos ha hb
  by_cases hd : 0 ≤ δ
  · rw [wedge_pos ha hb hd, wedge_pos ha hb hd]
    have h₀ := ramp_square h c₀
    have h₁ := ramp_square (sub_le_sub_right (mul_le_mul_of_nonneg_left h ha.le) δ) c₁
    simp only [wedgeArea, if_pos hd]
    field_simp
    linear_combination a*(a+b)*h₀ - h₁
  · rw [wedge_neg ha hb ((lt_of_not_ge hd).le), wedge_neg ha hb ((lt_of_not_ge hd).le)]
    have h₂ := ramp_square (add_le_add_left (mul_le_mul_of_nonneg_left h hb.le) δ) c₂
    simp only [wedgeArea, if_neg hd]
    field_simp
    linear_combination h₂

/-- Beyond both breaks the leading term depends on one source coordinate
only. It cancels under the four-corner alternating sum. -/
theorem wedgeArea_far {a b δ q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : 0 ≤ a*q-δ) (hg : 0 ≤ b*q+δ) :
    wedgeArea a b δ q = (b*q+δ)^2/(2*b*(a+b)) - ramp δ ^ 2/(2*a*b) := by
  unfold wedgeArea ramp
  split
  · rename_i h
    have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (by linarith only [hf,h] : 0 ≤ a*q) ha
    rw [max_eq_right hq, max_eq_right hf, max_eq_right h]
    field_simp
    ring
  · rename_i h
    rw [max_eq_right hg, max_eq_left ((lt_of_not_ge h).le)]
    simp

/-- Lower left plus upper right, minus the two opposite corners. -/
def corners (F : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) :=
  F x₀ y₀ - F x₁ y₀ - F x₀ y₁ + F x₁ y₁

/-- All internal boundaries disappear on a rectangular product partition. -/
theorem sum_corners (F : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, corners F (x i) (x (i+1)) (y j) (y (j+1))) =
      corners F (x 0) (x m) (y 0) (y n) := by
  let G (i j : ℕ) := F (x (i+1)) (y j) - F (x i) (y j)
  have he (i j : ℕ) : corners F (x i) (x (i+1)) (y j) (y (j+1)) =
      G i (j+1) - G i j := by unfold G corners; ring
  simp only [he, sum_range_sub]
  rw [sum_sub_distrib]
  unfold G
  rw [sum_range_sub (fun i => F (x i) (y n)), sum_range_sub (fun i => F (x i) (y 0))]
  unfold corners
  ring

/-- Affine source-to-target map on a single piece. -/
def affine (a u x : ℝ) := a*x+u

/-- Target separation measured from one boundary of a unit bin. -/
def sep (a b u v n x y : ℝ) := affine b v y - affine a u x - n

/-- Upper slice endpoint has passed both breaks. -/
def Beyond (a b u v n U x y : ℝ) : Prop :=
  0 ≤ a*(U-x-y)-sep a b u v n x y ∧
  0 ≤ b*(U-x-y)+sep a b u v n x y

def cornerArea (a b u v n U x y : ℝ) :=
  wedgeArea a b (sep a b u v n x y) (U-x-y)

def above (n x y : ℝ) := -(ramp (y-x-n) ^ 2) / 2

/-- In a corner primitive the correction term depends on x but not y. -/
theorem corner_transport {a b u v n U x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Beyond a b u v n U x y) :
    a*b*cornerArea a b u v n U x y =
      a*(b*U+v-(a+b)*x-u-n)^2 / (2*(a+b)) +
        above n (affine a u x) (affine b v y) := by
  unfold cornerArea
  rw [wedgeArea_far ha hb h.1 h.2]
  have he : b*(U-x-y)+sep a b u v n x y = b*U+v-(a+b)*x-u-n := by
    unfold sep affine
    ring
  rw [he]
  unfold above sep
  field_simp
  ring

/-- A rectangle cut by one target separation threshold. -/
theorem above_transport {a b u v n U x₀ x₁ y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ ({x₀,x₁} : Finset ℝ), ∀ y ∈ ({y₀,y₁} : Finset ℝ),
      Beyond a b u v n U x y) :
    a*b*corners (cornerArea a b u v n U) x₀ x₁ y₀ y₁ =
      corners (above n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  simp only [corners, mul_add, mul_sub]
  rw [corner_transport ha hb (h x₀ (by simp) y₀ (by simp)),
      corner_transport ha hb (h x₁ (by simp) y₀ (by simp)),
      corner_transport ha hb (h x₀ (by simp) y₁ (by simp)),
      corner_transport ha hb (h x₁ (by simp) y₁ (by simp))]
  ring

/-- Area of a source rectangle with target separation in [n,n+1]. -/
def binArea (a b u v n U x₀ x₁ y₀ y₁ : ℝ) :=
  corners (cornerArea a b u v n U) x₀ x₁ y₀ y₁ -
  corners (cornerArea a b u v (n+1) U) x₀ x₁ y₀ y₁

def binKernel (n x y : ℝ) := above n x y - above (n+1) x y

/-- The area in a separation bin scales by exactly the product of the
slopes. This avoids an appeal to a multivariate change of variables. -/
theorem bin_transport {a b u v n U x₀ x₁ y₀ y₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t ∈ ({n,n+1} : Finset ℝ), ∀ x ∈ ({x₀,x₁} : Finset ℝ),
      ∀ y ∈ ({y₀,y₁} : Finset ℝ), Beyond a b u v t U x y) :
    a*b*binArea a b u v n U x₀ x₁ y₀ y₁ =
      corners (binKernel n) (affine a u x₀) (affine a u x₁)
        (affine b v y₀) (affine b v y₁) := by
  unfold binArea
  rw [mul_sub, above_transport ha hb (h n (by simp)),
      above_transport ha hb (h (n+1) (by simp))]
  unfold corners binKernel
  ring

/-- Area above a threshold in a unit target square. -/
theorem unit_above (x y n : ℝ) :
    corners (above n) x (x+1) y (y+1) =
      (ramp (y-x-n+1)^2 - 2*ramp (y-x-n)^2 + ramp (y-x-n-1)^2)/2 := by
  unfold corners above
  rw [show y-(x+1)-n = y-x-n-1 by ring, show y+1-x-n = y-x-n+1 by ring,
      show y+1-(x+1)-n = y-x-n by ring]
  ring

theorem unit_above_left {x y n : ℝ} (h : y-x-n ≤ -1) :
    corners (above n) x (x+1) y (y+1) = 0 := by
  rw [unit_above]
  unfold ramp
  rw [max_eq_left (by linarith : y-x-n+1 ≤ 0), max_eq_left (by linarith : y-x-n ≤ 0),
      max_eq_left (by linarith : y-x-n-1 ≤ 0)]
  norm_num

theorem unit_above_right {x y n : ℝ} (h : 1 ≤ y-x-n) :
    corners (above n) x (x+1) y (y+1) = 1 := by
  rw [unit_above]
  unfold ramp
  rw [max_eq_right (by linarith : 0 ≤ y-x-n+1), max_eq_right (by linarith : 0 ≤ y-x-n),
      max_eq_right (by linarith : 0 ≤ y-x-n-1)]
  ring

theorem unit_above_mid {x y n : ℝ} (h : y-x-n = 0) :
    corners (above n) x (x+1) y (y+1) = 1/2 := by
  rw [unit_above, h]
  unfold ramp
  norm_num

/-- Each unit target square contributes to exactly two adjacent bins,
each with weight one half. -/
theorem unit_bin (i j n : ℤ) :
    corners (binKernel n) i (i+1) j (j+1) =
      if j-i = n ∨ j-i = n+1 then (1:ℝ)/2 else 0 := by
  have he : corners (binKernel n) i (i+1) j (j+1) =
      corners (above n) i (i+1) j (j+1) -
      corners (above ((n:ℝ)+1)) i (i+1) j (j+1) := by
    unfold corners binKernel
    ring
  rw [he]
  split
  · rename_i h
    rcases h with h | h
    · have h' : (j:ℝ)-i = n := by exact_mod_cast h
      rw [unit_above_mid (by linarith), unit_above_left (by linarith)]
      ring
    · have h' : (j:ℝ)-i = n+1 := by exact_mod_cast h
      rw [unit_above_right (by linarith), unit_above_mid (by linarith)]
      ring
  · rename_i h
    rcases (show j-i ≤ n-1 ∨ n+2 ≤ j-i by omega) with h' | h'
    · have h'' : (j:ℝ)-i ≤ n-1 := by exact_mod_cast h'
      rw [unit_above_left (by linarith), unit_above_left (by linarith)]
      ring
    · have h'' : (n:ℝ)+2 ≤ (j:ℝ)-i := by exact_mod_cast h'
      rw [unit_above_right (by linarith), unit_above_right (by linarith)]
      ring

/-! ## Packing the images of one slice -/

/-- Disjoint intervals in a common bounding interval fit inside its length.
The intervals may touch and some may have zero length. -/
theorem pack {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    {L U : ℝ} (h : L ≤ U)
    (bounds : ∀ i ∈ s, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ U)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    (∑ i ∈ s, (hi i - lo i)) ≤ U-L := by
  classical
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · rw [he, sum_empty]
      exact sub_nonneg.mpr h
    obtain ⟨i,hi₀,hmin⟩ := s.exists_min_image hi hn
    have hh := bounds i hi₀
    rw [← add_sum_erase _ _ hi₀]
    have hd : ∀ j ∈ s.erase i, ∀ k ∈ s.erase i, j ≠ k → hi j ≤ lo k ∨ hi k ≤ lo j :=
      fun j hj k hk => disj j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)
    by_cases hz : lo i = hi i
    · have hrest := ih (s.erase i) (erase_ssubset hi₀) h (fun j hj => bounds j (mem_of_mem_erase hj)) hd
      rw [hz, sub_self, zero_add]
      exact hrest
    · have hp : ∀ j ∈ s.erase i, hi i ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ U := by
        intro j hj
        have hjs := mem_of_mem_erase hj
        refine ⟨?_,(bounds j hjs).2⟩
        rcases disj i hi₀ j hjs (Ne.symm (mem_erase.mp hj).1) with he|he
        · exact he
        · have hj₁ := hmin j hjs
          exact False.elim (hz (le_antisymm hh.2.1 (hj₁.trans he)))
      have hrest := ih (s.erase i) (erase_ssubset hi₀) hh.2.2 hp hd
      linarith only [hrest, hh.1]

/-- Target separation on the source slice x+y=s. -/
def difference (u : ℝ → ℝ) (s x : ℝ) := u (s-x) - u x

theorem difference_anti {u : ℝ → ℝ} (hu : Monotone u) (s : ℝ) :
    Antitone (difference u s) := by
  intro x y h
  exact sub_le_sub (hu (by linarith : s-y ≤ s-x)) (hu h)

/-- The image length of a piece on which the coordinate maps are affine. -/
theorem difference_length {u : ℝ → ℝ} {a b c d s x y : ℝ}
    (hx : u x = affine a c x) (hy : u y = affine a c y)
    (hx' : u (s-x) = affine b d (s-x)) (hy' : u (s-y) = affine b d (s-y)) :
    difference u s x - difference u s y = (a+b)*(y-x) := by
  unfold difference
  rw [hx,hy,hx',hy']
  unfold affine
  ring

/-- On one signed separation bin, the sum of slice lengths times the
combined slopes is at most one. Empty pieces have no obligations. -/
theorem slice_packing {ι : Type*} (p : Finset ι) (x y A : ι → ℝ)
    (u : ℝ → ℝ) (hu : Monotone u) (s n : ℝ)
    (hin : ∀ i ∈ p, x i < y i →
      n ≤ difference u s (y i) ∧ difference u s (x i) ≤ n+1)
    (hlen : ∀ i ∈ p, x i < y i →
      difference u s (x i) - difference u s (y i) = A i * (y i - x i))
    (hdis : ∀ i ∈ p, x i < y i → ∀ j ∈ p, x j < y j → i ≠ j →
      y i ≤ x j ∨ y j ≤ x i) :
    (∑ i ∈ p, A i * ramp (y i - x i)) ≤ 1 := by
  classical
  let active := p.filter fun i => x i < y i
  have hd := difference_anti hu s
  have he : (∑ i ∈ p, A i * ramp (y i - x i)) =
      ∑ i ∈ active, (difference u s (x i) - difference u s (y i)) := by
    unfold active
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    unfold ramp
    split
    · rename_i h
      rw [max_eq_right (sub_nonneg.mpr h.le), hlen i hi h]
    · rename_i h
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), mul_zero]
  rw [he, show (1:ℝ) = n+1-n by ring]
  refine pack active (fun i => difference u s (y i)) (fun i => difference u s (x i))
    (by linarith) ?_ ?_
  · intro i hi
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    exact ⟨(hin i hp hq).1, hd hq.le, (hin i hp hq).2⟩
  · intro i hi j hj hij
    obtain ⟨hp,hq⟩ := mem_filter.mp hi
    obtain ⟨hr,ht⟩ := mem_filter.mp hj
    rcases hdis i hp hq j hr ht hij with h|h
    · exact Or.inr (hd h)
    · exact Or.inl (hd h)

/-- Passing a pointwise length bound through a finite quadrature rule of
total weight one, such as a trapezoid sum on a partition of a unit strip. -/
theorem area_packing {ι κ : Type*} (p : Finset ι) (t : Finset κ)
    (A area : ι → ℝ) (q : κ → ℝ) (length : κ → ι → ℝ)
    (hq : ∀ j ∈ t, 0 ≤ q j) (hq₁ : ∑ j ∈ t, q j = 1)
    (ha : ∀ i ∈ p, area i = ∑ j ∈ t, q j * length j i)
    (hc : ∀ j ∈ t, (∑ i ∈ p, A i * length j i) ≤ 1) :
    (∑ i ∈ p, A i * area i) ≤ 1 := by
  calc
    _ = ∑ i ∈ p, ∑ j ∈ t, q j * (A i * length j i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [ha i hi, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ t, q j * ∑ i ∈ p, A i * length j i := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ t, q j := sum_le_sum fun j hj =>
      (mul_le_mul_of_nonneg_left (hc j hj) (hq j hj)).trans_eq (mul_one _)
    _ = 1 := hq₁

/-- Both signs of every separation contribute at most one cubic moment
in aggregate. The indices of the tiles include the bin and its sign. -/
theorem separation_bound {ι : Type*} (s : Finset ι) (w : ι → Tile)
    (M : ℕ) (T : ℕ → ℝ) (label : ι → ℕ)
    (hr : ∀ i ∈ s, label i < M)
    (ht : ∀ i ∈ s, (w i).shift = T (label i+1))
    (hn : ∀ n : ℕ, 0 ≤ T n)
    (hpack : ∀ n < M, (∑ i ∈ s.filter (fun i => label i = n),
      ((w i).slope₁ + (w i).slope₂) * (w i).area) ≤ 2) :
    (∑ i ∈ s, (w i).separation) ≤ ∑ n ∈ range M, T (n+1) ^ 3 := by
  classical
  have hf : ∀ i ∈ s, label i ∈ range M := fun i hi => mem_range.mpr (hr i hi)
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_le_sum fun n hn' => ?_
  calc
    _ = (∑ i ∈ s.filter (fun i => label i = n),
          ((w i).slope₁ + (w i).slope₂) * (w i).area) * (T (n+1) ^ 3 / 2) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hp,h⟩ := mem_filter.mp hi
      unfold Tile.separation
      rw [ht i hp, h]
      ring
    _ ≤ 2 * (T (n+1) ^ 3 / 2) :=
      mul_le_mul_of_nonneg_right (hpack n (mem_range.mp hn'))
        (div_nonneg (pow_nonneg (hn _) _) (by norm_num))
    _ = _ := by ring

/-! ## Aggregating by source and target cells -/

/-- Ordered pairs of unit cells. -/
def cells (N : ℕ) := range N ×ˢ range N

/-- Twice the area in the unit square of the strip k ≤ x+y ≤ k+1,
multiplied by the product of the squared reference weights. -/
def referenceCost (N : ℕ) (G : ℕ → ℝ) (k : ℕ) :=
  ∑ p ∈ cells N, if p.1+p.2 = k ∨ p.1+p.2+1 = k
    then G p.1 ^ 2 * G p.2 ^ 2 else 0

/-- The area in a source cell is half in either of its incident strips. -/
theorem reference_bound {ι : Type*} (s : Finset ι) (w : ι → Tile)
    (N k : ℕ) (G : ℕ → ℝ) (src : ι → ℕ × ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hc : ∀ i ∈ s, src i ∈ cells N)
    (hw : ∀ i ∈ s, (w i).source₁ = G (src i).1 / Q ∧
                    (w i).source₂ = G (src i).2 / Q)
    (ha : ∀ p ∈ cells N, (∑ i ∈ s.filter (fun i => src i = p), (w i).area) =
      if p.1+p.2 = k ∨ p.1+p.2+1 = k then (1:ℝ)/2 else 0) :
    2 * Q ^ 4 * (∑ i ∈ s, (w i).reference) = referenceCost N G k := by
  classical
  rw [← sum_fiberwise_of_maps_to hc, referenceCost, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hcell : (∑ i ∈ s.filter (fun i => src i = p), (w i).reference) =
      (∑ i ∈ s.filter (fun i => src i = p), (w i).area) *
        (G p.1 / Q * (G p.2 / Q)) ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    rw [Tile.reference, (hw i hs).1, (hw i hs).2, he]
  rw [hcell, ha p hp]
  split
  · field_simp
  · ring

/-- Autocorrelation of a sequence restricted to the indicated unit cells. -/
def corr (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ cells M, if p.1 + n = p.2 then Z p.1 * Z p.2 else 0

def halfCell (i j n : ℕ) : ℝ := if i+n=j ∨ i+n+1=j then 1/2 else 0

theorem halfCell_eq (i j n : ℕ) :
    halfCell i j n = corners (binKernel (n:ℝ)) i (i+1) j (j+1) := by
  have h := unit_bin i j n
  push_cast at h
  rw [h, halfCell]
  split <;> split <;> first | rfl | omega

/-- Nonnegative-lag autocorrelations are exactly the cell sums that occur
in the area computation. -/
theorem half_sum (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ cells M, halfCell p.1 p.2 n * Z p.1 * Z p.2) =
      (corr M Z n + corr M Z (n+1)) / 2 := by
  unfold corr
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  unfold halfCell
  split_ifs <;> first | omega | ring

theorem both_sum (M : ℕ) (Z : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ cells M, (halfCell p.1 p.2 n + halfCell p.2 p.1 n) * Z p.1 * Z p.2) =
      corr M Z n + corr M Z (n+1) := by
  have he : (∑ p ∈ cells M, halfCell p.2 p.1 n * Z p.1 * Z p.2) =
      ∑ p ∈ cells M, halfCell p.1 p.2 n * Z p.1 * Z p.2 := by
    rw [cells, sum_product, sum_product, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [add_mul, sum_add_distrib]
  rw [he, half_sum]
  ring

/-- A target label records its two unit cells and the unsigned bin,
with index zero referring to the two bins next to zero. -/
abbrev Label := (ℕ × ℕ) × ℕ

def labels (M : ℕ) := cells M ×ˢ range M

def mass (w : Tile) := w.area * w.slope₁ * w.slope₂

theorem transported_sum {κ ι : Type*} (t : Finset κ) (s : Finset ι)
    (w : κ → ι → Tile) (M : ℕ) (Z : ℕ → ℝ) (tag : ι → Label)
    (hc : ∀ i ∈ s, tag i ∈ labels M)
    (hw : ∀ k ∈ t, ∀ i ∈ s, (w k i).target₁ = Z (tag i).1.1 ∧
      (w k i).target₂ = Z (tag i).1.2 ∧ (w k i).shift = corr M Z ((tag i).2+1))
    (ha : ∀ p ∈ labels M, (∑ k ∈ t, ∑ i ∈ s.filter (fun i => tag i = p), mass (w k i)) =
      halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2) :
    (∑ k ∈ t, ∑ i ∈ s, (w k i).transported) =
      ∑ n ∈ range M, (corr M Z n + corr M Z (n+1)) * corr M Z (n+1) ^ 2 := by
  classical
  have hg (k : κ) : (∑ i ∈ s, (w k i).transported) =
      ∑ p ∈ labels M, ∑ i ∈ s.filter (fun i => tag i = p), (w k i).transported :=
    (sum_fiberwise_of_maps_to hc _).symm
  simp_rw [hg]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ labels M, (halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2) *
         Z p.1.1 * Z p.1.2 * corr M Z (p.2+1) ^ 2 := by
      refine sum_congr rfl fun p hp => ?_
      rw [← ha p hp]
      simp only [sum_mul]
      refine sum_congr rfl fun k hk => sum_congr rfl fun i hi => ?_
      obtain ⟨hs,he⟩ := mem_filter.mp hi
      obtain ⟨h₁,h₂,h₃⟩ := hw k hk i hs
      rw [Tile.transported, h₁, h₂, h₃, he, mass]
      ring
    _ = _ := by
      rw [labels, sum_product, sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [← both_sum M Z n, sum_mul]

/-- The finite three-halves mass, with a square root instead of a real exponent. -/
def normMass (M : ℕ) (Z : ℕ → ℝ) :=
  ∑ i ∈ range M, Z i * Real.sqrt (Z i)

/-- A slope carrying the normalized target density gives the cubed identity. -/
theorem carries_of_slopes {w : Tile} {R : ℝ} (hR : 0 < R)
    (h₁ : w.source₁ = w.slope₁ * (w.target₁ * Real.sqrt w.target₁ / R))
    (h₂ : w.source₂ = w.slope₂ * (w.target₂ * Real.sqrt w.target₂ / R)) :
    w.Carries R := by
  constructor
  · rw [h₁, mul_pow, div_pow, mul_pow, Real.sq_sqrt w.target₁_nn]
    field_simp
  · rw [h₂, mul_pow, div_pow, mul_pow, Real.sq_sqrt w.target₂_nn]
    field_simp

/-- Geometric input for a finite set of transport tiles. A tile has the
same source cell and target label in all strips, with zero area in strips
where it is absent. The bounds involve only lengths, areas, and densities. -/
structure Design {ι : Type*} (s : Finset ι) (M N : ℕ) (Z G : ℕ → ℝ) (Q : ℝ) where
  w : ℕ → ι → Tile
  src : ι → ℕ × ℕ
  tag : ι → Label
  hsrc : ∀ i ∈ s, src i ∈ cells N
  htag : ∀ i ∈ s, tag i ∈ labels M
  source : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).source₁ = G (src i).1 / Q ∧
                   (w k i).source₂ = G (src i).2 / Q
  target : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).target₁ = Z (tag i).1.1 ∧
      (w k i).target₂ = Z (tag i).1.2 ∧ (w k i).shift = corr M Z ((tag i).2+1)
  carries : ∀ k ∈ range (2*N), ∀ i ∈ s, (w k i).Carries (normMass M Z)
  sourceAreas : ∀ k ∈ range (2*N), ∀ p ∈ cells N,
      (∑ i ∈ s.filter (fun i => src i = p), (w k i).area) =
      if p.1+p.2 = k ∨ p.1+p.2+1 = k then (1:ℝ)/2 else 0
  targetAreas : ∀ p ∈ labels M, (∑ k ∈ range (2*N),
      ∑ i ∈ s.filter (fun i => tag i = p), mass (w k i)) =
      halfCell p.1.1 p.1.2 p.2 + halfCell p.1.2 p.1.1 p.2
  packing : ∀ k ∈ range (2*N), ∀ n < M, (∑ i ∈ s.filter (fun i => (tag i).2 = n),
      ((w k i).slope₁ + (w k i).slope₂) * (w k i).area) ≤ 2

/-- An arithmetic criterion for the positive-shift inequality with the
rational coefficient 324761/1000000. Neither a sharp continuous Young
inequality nor any bound for the shift sum is a premise. The finite
transport design and reference-number checks remain explicit inputs. -/
theorem shifts_of_design {ι : Type*} {s : Finset ι} {M N : ℕ}
    {Z G : ℕ → ℝ} {Q : ℝ} (design : Design s M N Z G Q)
    (hZ : ∀ i : ℕ, 0 ≤ Z i) (hdec : ∀ n < M, corr M Z (n+1) ≤ corr M Z n)
    (D : ℕ → ℝ) (hD : ∀ k ∈ range (2*N), 0 ≤ D k)
    (hQ : 0 < Q)
    (hcube : ∀ k ∈ range (2*N), referenceCost N G k ≤ D k ^ 3)
    (hbound : 1000000 * (∑ k ∈ range (2*N), D k) ^ 3 ≤ 324761 * 16 * Q ^ 4) :
    (∑ n ∈ range M, corr M Z (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * normMass M Z ^ 4 := by
  have hn (n : ℕ) : 0 ≤ corr M Z n := by
    refine sum_nonneg fun p _ => ?_
    split
    · exact mul_nonneg (hZ _) (hZ _)
    · exact le_rfl
  refine positive_shifts_of_tiles (range (2*N)) (fun _ => s) design.w D M (corr M Z)
    hQ hn hdec hD hbound design.carries ?_ ?_ ?_
  · intro k hk
    rw [reference_bound s (design.w k) N k G design.src hQ design.hsrc
      (design.source k hk) (design.sourceAreas k hk)]
    exact hcube k hk
  · intro k hk
    exact separation_bound s (design.w k) M (corr M Z) (fun i => (design.tag i).2)
      (fun i hi => mem_range.mp (mem_product.mp (design.htag i hi)).2)
      (fun i hi => (design.target k hk i hi).2.2) hn (design.packing k hk)
  · exact transported_sum _ s design.w M Z design.tag design.htag design.target design.targetAreas

/-! ## Packing the reference convolution in a single natural number

The coefficient tested for strip k is the sum of two adjacent coefficients
of the square of a polynomial. Encode this square at a sufficiently large
integer base. The following lemmas establish extraction of its digits
without any assumption that the product was computed by a trusted routine.
-/

def packNat (N B : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * B ^ i

def stripDigit (N : ℕ) (G : ℕ → ℕ) (k : ℕ) :=
  ∑ p ∈ cells N, if p.1+p.2 = k ∨ p.1+p.2+1 = k
    then G p.1 ^ 2 * G p.2 ^ 2 else 0

def encoded (N B : ℕ) (G : ℕ → ℕ) :=
  packNat N B (fun i => G i ^ 2) ^ 2 * (B+1)

theorem packNat_succ (N B : ℕ) (f : ℕ → ℕ) :
    packNat (N+1) B f = f 0 + B * packNat N B (fun i => f (i+1)) := by
  unfold packNat
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem packNat_digit {N B k : ℕ} (f : ℕ → ℕ) (hk : k < N)
    (h : ∀ i < N, f i < B) :
    (packNat N B f / B ^ k) % B = f k := by
  induction N generalizing k f with
  | zero => omega
  | succ N ih =>
    have h₀ := h 0 (Nat.zero_lt_succ N)
    have hB := Nat.zero_lt_of_lt h₀
    rw [packNat_succ]
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt h₀, zero_add]
      exact ih (fun i => f (i+1)) (by omega) (fun i hi => h (i+1) (by omega))

theorem packNat_stripDigit (N B : ℕ) (G : ℕ → ℕ) :
    packNat (2*N) B (stripDigit N G) = encoded N B G := by
  unfold packNat stripDigit
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ cells N, (G p.1 ^ 2 * B ^ p.1) * (G p.2 ^ 2 * B ^ p.2) * (B+1) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      rw [mem_range] at hl hr
      have h₀ : p.1+p.2 ∈ range (2*N) := mem_range.mpr (by omega)
      have h₁ : p.1+p.2+1 ∈ range (2*N) := mem_range.mpr (by omega)
      have he (k : ℕ) :
          (if p.1+p.2 = k ∨ p.1+p.2+1 = k then G p.1 ^ 2 * G p.2 ^ 2 else 0) * B ^ k =
          (if p.1+p.2 = k then G p.1 ^ 2 * G p.2 ^ 2 * B ^ k else 0) +
          (if p.1+p.2+1 = k then G p.1 ^ 2 * G p.2 ^ 2 * B ^ k else 0) := by
        split_ifs <;> omega
      rw [sum_congr rfl (fun k _ => he k), sum_add_distrib, sum_ite_eq, sum_ite_eq,
          if_pos h₀, if_pos h₁, pow_succ, pow_add]
      ring
    _ = _ := by
      rw [cells, sum_product]
      unfold encoded packNat
      rw [sq]
      simp only [sum_mul, mul_sum]
      rw [sum_comm]

theorem stripDigit_bound {N M : ℕ} (G : ℕ → ℕ) (hG : ∀ i < N, G i ≤ M) (k : ℕ) :
    stripDigit N G k ≤ N*N*M^4 := by
  calc
    _ ≤ ∑ _p ∈ cells N, M ^ 4 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      split
      · exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (hG _ (mem_range.mp hl)) 2)
          (Nat.pow_le_pow_left (hG _ (mem_range.mp hr)) 2)) (by rw [← pow_add])
      · exact Nat.zero_le _
    _ = _ := by rw [sum_const, cells, card_product, card_range, smul_eq_mul]

theorem referenceCost_encoded {N M B k : ℕ} (G : ℕ → ℕ)
    (hk : k ∈ range (2*N)) (hG : ∀ i < N, G i ≤ M) (hB : N*N*M^4 < B) :
    referenceCost N (fun i => G i) k = ↑((encoded N B G / B ^ k) % B) := by
  rw [← packNat_stripDigit,
    packNat_digit (stripDigit N G) (mem_range.mp hk)
      (fun i _ => lt_of_le_of_lt (stripDigit_bound G hG i) hB)]
  unfold referenceCost stripDigit
  push_cast
  rfl

/-- Only packed integer comparisons and a geometric transport design
are required for the positive-shift bound in this version. -/
theorem shifts_of_packed {ι : Type*} {s : Finset ι} {M N B H : ℕ}
    {Z : ℕ → ℝ} (G D : ℕ → ℕ)
    (design : Design s M N Z (fun i => G i) (↑(∑ i ∈ range N, G i)))
    (hZ : ∀ i : ℕ, 0 ≤ Z i) (hdec : ∀ n < M, corr M Z (n+1) ≤ corr M Z n)
    (hG : ∀ i < N, G i ≤ H) (hB : N*N*H^4 < B)
    (hQ : 0 < ∑ i ∈ range N, G i)
    (hcube : ∀ k ∈ range (2*N), (encoded N B G / B ^ k) % B ≤ D k ^ 3)
    (hbound : 1000000 * (∑ k ∈ range (2*N), D k) ^ 3 ≤
      324761 * 16 * (∑ i ∈ range N, G i) ^ 4) :
    (∑ n ∈ range M, corr M Z (n+1) ^ 3) ≤ (324761/1000000 : ℝ) * normMass M Z ^ 4 := by
  refine shifts_of_design design hZ hdec (fun i => D i) (fun i _ => Nat.cast_nonneg _)
    (by exact_mod_cast hQ) ?_ ?_
  · intro k hk
    rw [referenceCost_encoded G hk hG hB]
    exact_mod_cast hcube k hk
  · exact_mod_cast hbound

end Peng.Ramps
