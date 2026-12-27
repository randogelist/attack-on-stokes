import EmporerAllDimensions.DimensionFractal.Spine.Geometry

/-!
# Limit shapes and their outer edges

A point is admitted whenever one pair of bounded ternary trajectories
has nonzero digits at every step. This convention retains both addresses
on shared grid lines.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

def shape (F : Array3) : Set (ℝ × ℝ) :=
  {p | ∃ (i j : Digits) (X Y : ℕ → ℝ),
    X 0 = p.1 ∧ Y 0 = p.2 ∧ Trajectory i X ∧ Trajectory j Y ∧
    ∀ k, F (i k).val (j k).val ≠ 0}

theorem shape_inside {F : Array3} {x y : ℝ} (h : (x,y) ∈ shape F) :
    (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) := by
  obtain ⟨i, j, X, Y, hx, hy, hi, hj, _⟩ := h
  change X 0 = x at hx
  change Y 0 = y at hy
  rw [← hx, ← hy]
  exact ⟨⟨(hi 0).1, (hi 0).2.1⟩, ⟨(hj 0).1, (hj 0).2.1⟩⟩

theorem shape_step (F : Array3) (x y : ℝ) :
    (x,y) ∈ shape F ↔ ∃ (a b : Fin 3) (u v : ℝ),
      F a.val b.val ≠ 0 ∧ (u,v) ∈ shape F ∧
      3*x = (a.val : ℝ) + u ∧ 3*y = (b.val : ℝ) + v := by
  constructor
  · rintro ⟨i, j, X, Y, hx, hy, hi, hj, ha⟩
    change X 0 = x at hx
    change Y 0 = y at hy
    rw [← hx, ← hy]
    refine ⟨i 0, j 0, X 1, Y 1, ha 0, ?_, (hi 0).2.2, (hj 0).2.2⟩
    exact ⟨fun k => i (k+1), fun k => j (k+1), fun k => X (k+1),
      fun k => Y (k+1), rfl, rfl, fun k => hi (k+1), fun k => hj (k+1),
      fun k => ha (k+1)⟩
  · rintro ⟨a, b, u, v, hab, huv, hx, hy⟩
    obtain ⟨i, j, X, Y, hu, hv, hi, hj, ha⟩ := huv
    change X 0 = u at hu
    change Y 0 = v at hv
    rw [← hu] at hx
    rw [← hv] at hy
    refine ⟨push a i, push b j, push x X, push y Y, rfl, rfl,
      prepend_digit hi a x hx, prepend_digit hj b y hy, ?_⟩
    intro k
    cases k with
    | zero => exact hab
    | succ k => exact ha k

private def pickDigit (t : ℝ) : Fin 3 :=
  if 3*t ≤ 1 then 0 else if 3*t ≤ 2 then 1 else 2

private theorem pickDigit_bounds (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    ((pickDigit t).val : ℝ) ≤ 3*t ∧ 3*t ≤ ((pickDigit t).val : ℝ) + 1 := by
  obtain ⟨hl, hu⟩ := ht
  by_cases h₁ : 3*t ≤ 1
  · rw [pickDigit, if_pos h₁]
    change ((0 : ℕ) : ℝ) ≤ 3*t ∧ 3*t ≤ ((0 : ℕ) : ℝ) + 1
    rw [Nat.cast_zero]
    constructor <;> linarith
  · by_cases h₂ : 3*t ≤ 2
    · rw [pickDigit, if_neg h₁, if_pos h₂]
      change ((1 : ℕ) : ℝ) ≤ 3*t ∧ 3*t ≤ ((1 : ℕ) : ℝ) + 1
      rw [Nat.cast_one]
      constructor <;> linarith
    · rw [pickDigit, if_neg h₁, if_neg h₂]
      change ((2 : ℕ) : ℝ) ≤ 3*t ∧ 3*t ≤ ((2 : ℕ) : ℝ) + 1
      rw [Nat.cast_ofNat]
      constructor <;> linarith

private def tails (t : ℝ) : ℕ → ℝ
  | 0 => t
  | k+1 => 3 * tails t k - ((pickDigit (tails t k)).val : ℝ)

private theorem has_trajectory (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    ∃ (i : Digits) (X : ℕ → ℝ), X 0 = t ∧ Trajectory i X := by
  have hb (k : ℕ) : 0 ≤ tails t k ∧ tails t k ≤ 1 := by
    induction k with
    | zero => exact ht
    | succ k ih =>
      obtain ⟨hl, hu⟩ := pickDigit_bounds (tails t k) ih
      rw [tails]
      constructor <;> linarith only [hl, hu]
  refine ⟨fun k => pickDigit (tails t k), tails t, rfl, ?_⟩
  intro k
  refine ⟨(hb k).1, (hb k).2, ?_⟩
  change 3 * tails t k = ((pickDigit (tails t k)).val : ℝ) + tails t (k+1)
  rw [tails]
  ring

private theorem left_endpoint : Trajectory (fun _ => 0) (fun _ => 0) := by
  simp [Trajectory]

private theorem right_endpoint : Trajectory (fun _ => 2) (fun _ => 1) := by
  intro k
  change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (3 : ℝ)*1 = ((2 : ℕ) : ℝ) + 1
  norm_num

private theorem fixed_right (j : Fin 3) : D 2 j.val ≠ 0 := by
  fin_cases j <;> decide

private theorem fixed_top (i : Fin 3) : D i.val 2 ≠ 0 := by
  fin_cases i <;> decide

private theorem moving_right (j : Fin 3) : P 2 j.val ≠ 0 := by
  fin_cases j <;> decide

theorem D_boundary (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (he : x=0 ∨ x=1 ∨ y=0 ∨ y=1) : (x,y) ∈ shape D := by
  obtain ⟨i, X, hX, hi⟩ := has_trajectory x hx
  obtain ⟨j, Y, hY, hj⟩ := has_trajectory y hy
  rcases he with h | h | h | h
  · refine ⟨fun _ => 0, j, fun _ => 0, Y, h.symm, hY, left_endpoint, hj, ?_⟩
    intro k
    change D 0 (j k).val ≠ 0
    simp
  · exact ⟨fun _ => 2, j, fun _ => 1, Y, h.symm, hY, right_endpoint, hj,
      fun k => fixed_right (j k)⟩
  · refine ⟨i, fun _ => 0, X, fun _ => 0, hX, h.symm, hi, left_endpoint, ?_⟩
    intro k
    change D (i k).val 0 ≠ 0
    simp
  · exact ⟨i, fun _ => 2, X, fun _ => 1, hX, h.symm, hi, right_endpoint,
      fun k => fixed_top (i k)⟩

theorem P_boundary (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (he : x=1 ∨ y=0) : (x,y) ∈ shape P := by
  rcases he with h | h
  · obtain ⟨j, Y, hY, hj⟩ := has_trajectory y hy
    exact ⟨fun _ => 2, j, fun _ => 1, Y, h.symm, hY, right_endpoint, hj,
      fun k => moving_right (j k)⟩
  · obtain ⟨i, X, hX, hi⟩ := has_trajectory x hx
    refine ⟨i, fun _ => 0, X, fun _ => 0, hX, h.symm, hi, left_endpoint, ?_⟩
    intro k
    change P (i k).val 0 ≠ 0
    simp [P]

end EmporerAllDimensions.DimensionFractal
end
