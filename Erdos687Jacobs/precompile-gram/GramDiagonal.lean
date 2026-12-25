import Mathlib

/-!
Generic finite weighted Gram diagonalization, extracted from
FrontierPrime.Spine.Diagonal. The interface is independent of the
FrontierPrime-specific Plan and density carriers.
-/

open scoped BigOperators

namespace Erdos687Gram

def form (D : Finset ℕ) (w : ℕ → ℝ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * G d e

/-- A positive Gram kernel represented by weighted feature vectors,
with the project-native normalized transform identity. -/
structure Diagonal (D : Finset ℕ) (w : ℕ → ℝ)
    (G : ℕ → ℕ → ℝ) (b : ℕ → ℝ) where
  one : 1 ∈ D
  T : ℕ → ℕ → ℝ
  pos : ∀ l ∈ D, 0 < b l
  gram : ∀ d ∈ D, ∀ e ∈ D,
    G d e = ∑ l ∈ D, (b l)⁻¹ * T l d * T l e
  weighted_sq : ∀ l ∈ D,
    (∑ d ∈ D, w d * T l d) ^ 2 = (b l / (∑ j ∈ D, b j)) ^ 2

theorem Diagonal.mass_pos {D : Finset ℕ} {w : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (h : Diagonal D w G b) :
    0 < ∑ j ∈ D, b j :=
  Finset.sum_pos h.pos ⟨1, h.one⟩

/-- Expand the Gram factors and collect both index sums into one square. -/
theorem Diagonal.expand {D : Finset ℕ} {w : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (h : Diagonal D w G b) :
    form D w G =
      ∑ l ∈ D, (b l)⁻¹ * (∑ d ∈ D, w d * h.T l d) ^ 2 := by
  unfold form
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ l ∈ D,
        (b l)⁻¹ * ((w d * h.T l d) * (w e * h.T l e)) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      refine Finset.sum_congr rfl ?_
      intro e he
      rw [h.gram d hd e he, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l hl
      ring
    _ = ∑ d ∈ D, ∑ l ∈ D, ∑ e ∈ D,
        (b l)⁻¹ * ((w d * h.T l d) * (w e * h.T l e)) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Finset.sum_comm]
    _ = ∑ l ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        (b l)⁻¹ * ((w d * h.T l d) * (w e * h.T l e)) := by
      rw [Finset.sum_comm]
    _ = ∑ l ∈ D, (b l)⁻¹ * (∑ d ∈ D, w d * h.T l d) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d hd
      ring

/-- The project-native normalized Gram certificate has exact reciprocal
mass. This is the finite algebraic receiver for D94 variable-density forms. -/
theorem Diagonal.form_eq {D : Finset ℕ} {w : ℕ → ℝ}
    {G : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (h : Diagonal D w G b) :
    form D w G = 1 / (∑ j ∈ D, b j) := by
  have hmass : (∑ j ∈ D, b j) ≠ 0 := h.mass_pos.ne'
  rw [h.expand]
  calc
    _ = ∑ l ∈ D, b l / (∑ j ∈ D, b j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [h.weighted_sq l hl]
      field_simp [(h.pos l hl).ne', hmass] <;> ring
    _ = 1 / (∑ j ∈ D, b j) := by
      rw [← Finset.sum_div]
      field_simp [hmass] <;> ring

end Erdos687Gram
