import Spine.BandMatrix
import Mathlib.Tactic.Linarith

/-! A finite vector test for midpoint comparison. Strict slack gives a
witness without requiring a maximizer of the middle quadratic quotient. -/

namespace SteklovOdd

def MatrixWitness (N : ℕ) (x y z ε : ℝ) : Prop :=
  ∀ v w : Fin N → ℝ, ∃ u : Fin N → ℝ,
    matrixRatio x v + matrixRatio z w < 2 * matrixRatio y u + ε

private theorem matrixRange_nonempty (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (Set.range (matrixRatio (N := N) α)).Nonempty := by
  rw [← bandValues_eq_matrixRange N ha]
  exact bandValues_nonempty N α

theorem matrixRatio_le_matrixProfile {N : ℕ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (v : Fin N → ℝ) : matrixRatio α v ≤ matrixProfile N α := by
  have hb := bandValues_bdd N α
  rw [bandValues_eq_matrixRange N ha] at hb
  exact le_csSup hb ⟨v, rfl⟩

/-- In the strict direction one middle vector even works simultaneously
for every pair of endpoint vectors. -/
theorem matrixWitness_uniform_of_lt {N : ℕ} {x y z ε : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (h : matrixProfile N x + matrixProfile N z < 2 * matrixProfile N y + ε) :
    ∃ u : Fin N → ℝ, ∀ v w : Fin N → ℝ,
      matrixRatio x v + matrixRatio z w < 2 * matrixRatio y u + ε := by
  have ht : (matrixProfile N x + matrixProfile N z - ε) / 2 < matrixProfile N y := by
    linarith only [h]
  obtain ⟨q, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (matrixRange_nonempty N hy) ht
  refine ⟨u, ?_⟩
  intro v w
  exact (add_le_add (matrixRatio_le_matrixProfile hx v)
    (matrixRatio_le_matrixProfile hz w)).trans_lt (by linarith only [hu])

theorem matrixWitness_of_lt {N : ℕ} {x y z ε : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (h : matrixProfile N x + matrixProfile N z < 2 * matrixProfile N y + ε) :
    MatrixWitness N x y z ε := by
  obtain ⟨u, hu⟩ := matrixWitness_uniform_of_lt hx hy hz h
  exact fun v w => ⟨u, hu v w⟩

theorem MatrixWitness.le {N : ℕ} {x y z ε : ℝ} (h : MatrixWitness N x y z ε)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    matrixProfile N x + matrixProfile N z ≤ 2 * matrixProfile N y + ε := by
  have left (v : Fin N → ℝ) :
      matrixProfile N z ≤ 2 * matrixProfile N y + ε - matrixRatio x v := by
    refine csSup_le (matrixRange_nonempty N hz) ?_
    rintro q ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := h v w
    linarith only [hu, matrixRatio_le_matrixProfile hy u]
  apply le_sub_iff_add_le.mp
  refine csSup_le (matrixRange_nonempty N hx) ?_
  rintro q ⟨v, rfl⟩
  linarith only [left v]

end SteklovOdd
