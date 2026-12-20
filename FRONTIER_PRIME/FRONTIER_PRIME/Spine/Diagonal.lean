import FRONTIER_PRIME.Spine.Sift

/-!
# Finite diagonalization of the main sieve form

The rows of T need only be normalized up to sign.  All identities and
positivity assumptions are restricted to the support of the given plan.
-/

noncomputable section
namespace FrontierPrime

structure Diagonal {X : ℕ} (p : Plan X) (G : ℕ → ℕ → ℝ) (b : ℕ → ℝ) where
  T : ℕ → ℕ → ℝ
  pos : ∀ l ∈ p.D, 0 < b l
  gram : ∀ d ∈ p.D, ∀ e ∈ p.D,
    G d e = ∑ l ∈ p.D, (b l)⁻¹ * T l d * T l e
  weighted_sq : ∀ l ∈ p.D,
    (∑ d ∈ p.D, p.w d * T l d) ^ 2 = (b l / (∑ j ∈ p.D, b j)) ^ 2

variable {X : ℕ} {p : Plan X} {G : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

theorem Diagonal.mass_pos (h : Diagonal p G b) : 0 < ∑ j ∈ p.D, b j :=
  Finset.sum_pos h.pos ⟨1, p.one⟩

/-- Expand the Gram factors and collect both index sums into one square. -/
theorem Diagonal.expand (h : Diagonal p G b) :
    sieveForm p.D p.w G =
      ∑ l ∈ p.D, (b l)⁻¹ * (∑ d ∈ p.D, p.w d * h.T l d) ^ 2 := by
  unfold sieveForm
  calc
    _ = ∑ d ∈ p.D, ∑ e ∈ p.D, ∑ l ∈ p.D,
        (b l)⁻¹ * ((p.w d * h.T l d) * (p.w e * h.T l e)) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      refine Finset.sum_congr rfl ?_
      intro e he
      rw [h.gram d hd e he, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      ring
    _ = ∑ d ∈ p.D, ∑ l ∈ p.D, ∑ e ∈ p.D,
        (b l)⁻¹ * ((p.w d * h.T l d) * (p.w e * h.T l e)) := by
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [Finset.sum_comm]
    _ = ∑ l ∈ p.D, ∑ d ∈ p.D, ∑ e ∈ p.D,
        (b l)⁻¹ * ((p.w d * h.T l d) * (p.w e * h.T l e)) := by
      rw [Finset.sum_comm]
    _ = ∑ l ∈ p.D, (b l)⁻¹ * (∑ d ∈ p.D, p.w d * h.T l d) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem Diagonal.form_eq (h : Diagonal p G b) :
    sieveForm p.D p.w G = 1 / (∑ j ∈ p.D, b j) := by
  have hmass : (∑ j ∈ p.D, b j) ≠ 0 := h.mass_pos.ne'
  rw [h.expand]
  calc
    _ = ∑ l ∈ p.D, b l / (∑ j ∈ p.D, b j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro l hl
      rw [h.weighted_sq l hl]
      field_simp [(h.pos l hl).ne', hmass] <;> ring
    _ = 1 / (∑ j ∈ p.D, b j) := by
      rw [← Finset.sum_div]
      field_simp [hmass] <;> ring

end FrontierPrime
end
