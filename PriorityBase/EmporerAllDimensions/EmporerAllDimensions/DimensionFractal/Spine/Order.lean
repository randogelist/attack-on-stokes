import EmporerAllDimensions.DimensionFractal.Spine.Boundary
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Order of the Pascal coordinates and the two open bars

The digit comparison is made on one chosen address. The resulting order and
the exclusion of the open bars hold independently of any choice of address
at ternary boundary points.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

/-- On every permitted Pascal address, the second prefix is no larger
than the first. -/
theorem P_address_le {i j : Digits} (hp : ∀ k, P (i k).val (j k).val ≠ 0)
    (r : ℕ) : address j r ≤ address i r := by
  have digit_le (k : ℕ) : (j k).val ≤ (i k).val := by
    by_contra h
    apply hp k
    unfold P
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero]
  induction r with
  | zero => simp [address]
  | succ r ih =>
    rw [address, address]
    exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (digit_le r)

/-- A positive gap between the coordinates in the opposite order would
eventually exceed the unit remainder in the scaled address. -/
theorem P_order {x y : ℝ} (h : (x,y) ∈ shape P) : y ≤ x := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, hp⟩ := h
  change X 0 = x at hx
  change Y 0 = y at hy
  rw [← hx, ← hy]
  by_contra hbad
  have hpos : 0 < Y 0 - X 0 := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (1 / (Y 0 - X 0)) (show (1:ℝ) < 3 by norm_num)
  have haddr : (address j r : ℝ) ≤ (address i r : ℝ) := by
    exact_mod_cast P_address_le hp r
  have hgap := (div_lt_iff₀ hpos).mp hr
  rw [mul_sub, hj.scale r, hi.scale r] at hgap
  linarith only [hgap, haddr, (hi r).1, (hj r).2.1]

private theorem allowed_support {a b : Fin 3} (h : Allowed a b) :
    P a.val b.val ≠ 0 ∧ D a.val b.val ≠ 0 := by
  apply (J_one_iff a.val b.val).mp
  rw [J_digit, if_pos h]

theorem carpet_to_P {x y : ℝ} (h : (x,y) ∈ carpet) : (x,y) ∈ shape P := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, ha⟩ := h
  exact ⟨i, j, X, Y, hx, hy, hi, hj, fun k => (allowed_support (ha k)).1⟩

theorem carpet_to_D {x y : ℝ} (h : (x,y) ∈ carpet) : (x,y) ∈ shape D := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, ha⟩ := h
  exact ⟨i, j, X, Y, hx, hy, hi, hj, fun k => (allowed_support (ha k)).2⟩

/-- Neither open bar bounding the missing central square belongs to the
jointly coded carpet. The endpoints are deliberately excluded. -/
theorem no_bar {x y : ℝ} (h : (x,y) ∈ carpet) :
    ¬ ((1 < 3*x ∧ 3*x < 2 ∧ 3*y = 1) ∨ (3*x = 2 ∧ 1 < 3*y ∧ 3*y < 2)) := by
  obtain ⟨a, b, u, v, hab, huv, hx, hy⟩ := (self_similar x y).mp h
  have hord : v ≤ u := P_order (carpet_to_P huv)
  obtain ⟨hu, hv⟩ := inside huv
  have ha : Allowed a b := by
    by_contra hn
    rw [J_digit, if_neg hn] at hab
    exact zero_ne_one hab
  rcases ha with hb | ha
  · rw [hb, Nat.cast_zero, zero_add] at hy
    rintro (⟨hl, hr, he⟩ | ⟨_, hl, _⟩)
    · have hd : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases hd with hd | hd | hd <;> rw [hd] at hx <;> norm_num at hx <;>
        linarith only [hx, hy, hl, hr, he, hord, hu.2]
    · linarith only [hl, hy, hv.2]
  · rw [ha, Nat.cast_ofNat] at hx
    rintro (⟨_, hr, _⟩ | ⟨he, hl, hr⟩)
    · linarith only [hr, hx, hu.1]
    · have hd : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
      rcases hd with hd | hd | hd <;> rw [hd] at hy <;> norm_num at hy <;>
        linarith only [hx, hy, hl, hr, he, hord, hv.1]

end EmporerAllDimensions.DimensionFractal
