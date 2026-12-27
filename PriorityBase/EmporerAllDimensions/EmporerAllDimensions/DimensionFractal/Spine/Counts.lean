import EmporerAllDimensions.DimensionFractal.Spine.Joint
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact populations on the full ternary grid

Each count sums the indicator evaluated at the actual integer addresses
in the square. No digit-word parametrization is assumed.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

open Finset

def fiber (F : Array3) (r m : ℕ) : ℕ :=
  ∑ n ∈ range (3^r), hit (F m n)

def cells (F : Array3) (r : ℕ) : ℕ :=
  ∑ m ∈ range (3^r), fiber F r m

def weight (F : Array3) (i : ℕ) : ℕ :=
  hit (F i 0) + hit (F i 1) + hit (F i 2)

private theorem triples (N : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range (3*N), g i) =
      ∑ m ∈ range N, (g (3*m) + g (3*m+1) + g (3*m+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ]
    change (∑ i ∈ range (3*N+1+1+1), g i) = _
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [Nat.add_assoc]

theorem Digital.fiber_step {F : Array3} (h : Digital F) (r m : ℕ) (i : Fin 3) :
    fiber F (r+1) (3*m+i.val) = weight F i.val * fiber F r m := by
  unfold fiber
  rw [pow_succ', triples, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hx (j : Fin 3) :
      hit (F (3*m+i.val) (3*b+j.val)) = hit (F m b) * hit (F i.val j.val) := by
    rw [h m b i j, hit_mul]
  have h₀ : hit (F (3*m+i.val) (3*b)) = hit (F m b) * hit (F i.val 0) := hx 0
  have h₁ : hit (F (3*m+i.val) (3*b+1)) = hit (F m b) * hit (F i.val 1) := hx 1
  have h₂ : hit (F (3*m+i.val) (3*b+2)) = hit (F m b) * hit (F i.val 2) := hx 2
  unfold weight
  rw [h₀, h₁, h₂, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm]

theorem fiber_zero (F : Array3) (m : ℕ) (h : F m 0 = 1) : fiber F 0 m = 1 := by
  simp [fiber, hit, h]

private theorem weighted_total (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ) (h₀ : f 0 0 = 1)
    (hs : ∀ (r m : ℕ) (i : Fin 3), f (r+1) (3*m+i.val) = w i.val * f r m)
    (r : ℕ) :
    (∑ m ∈ range (3^r), f r m) = (w 0 + w 1 + w 2)^r := by
  induction r with
  | zero => simp [h₀]
  | succ r ih =>
    rw [pow_succ', triples, pow_succ' (w 0 + w 1 + w 2), ← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have h0 : f (r+1) (3*m) = w 0 * f r m := hs r m 0
    have h1 : f (r+1) (3*m+1) = w 1 * f r m := hs r m 1
    have h2 : f (r+1) (3*m+2) = w 2 * f r m := hs r m 2
    rw [h0, h1, h2, Nat.add_mul, Nat.add_mul]

theorem Digital.total {F : Array3} (h : Digital F) (h₀ : F 0 0 = 1) (r : ℕ) :
    cells F r = (weight F 0 + weight F 1 + weight F 2)^r :=
  weighted_total (fiber F) (weight F) (fiber_zero F 0 h₀) h.fiber_step r

theorem P_cells (r : ℕ) : cells P r = 6^r := by
  have h : Digital P := P_ternary
  rw [h.total (by decide), show weight P 0 + weight P 1 + weight P 2 = 6 by decide]

theorem D_cells (r : ℕ) : cells D r = 8^r := by
  have h : Digital D := D_ternary
  rw [h.total (by decide), show weight D 0 + weight D 1 + weight D 2 = 8 by decide]

theorem J_cells (r : ℕ) : cells J r = 5^r := by
  have h : Digital J := J_ternary
  rw [h.total (by decide), show weight J 0 + weight J 1 + weight J 2 = 5 by decide]

/-- The joint distribution of the two fiber sizes, at all natural orders.
The convention for zero exponents is the ordinary natural power. -/
theorem mixed_moments (r u v : ℕ) :
    (∑ m ∈ range (3^r), (fiber D r m)^u * (fiber J r m)^v) =
      (3^u + 2^u + 3^(u+v))^r := by
  have hd : Digital D := D_ternary
  have hj : Digital J := J_ternary
  let f := fun t m => (fiber D t m)^u * (fiber J t m)^v
  let w := fun i => (weight D i)^u * (weight J i)^v
  have hz : f 0 0 = 1 := by
    simp only [f, fiber_zero D 0 (by decide), fiber_zero J 0 (by decide), one_pow, one_mul]
  have hs (t m : ℕ) (i : Fin 3) : f (t+1) (3*m+i.val) = w i.val * f t m := by
    dsimp only [f, w]
    rw [hd.fiber_step, hj.fiber_step, mul_pow, mul_pow, mul_mul_mul_comm]
  have hw : w 0 + w 1 + w 2 = 3^u + 2^u + 3^(u+v) := by
    dsimp only [w]
    rw [show weight D 0 = 3 by decide, show weight D 1 = 2 by decide,
      show weight D 2 = 3 by decide, show weight J 0 = 1 by decide,
      show weight J 1 = 1 by decide, show weight J 2 = 3 by decide,
      one_pow, mul_one, mul_one, pow_add]
  rw [← hw]
  exact weighted_total f w hz hs r

end EmporerAllDimensions.DimensionFractal
