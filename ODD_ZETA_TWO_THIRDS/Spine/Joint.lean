import Spine.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# BX01. Simultaneous elimination and grid equations

Index the unknowns by a denominator and a basis element. An elimination
row fixes the basis element, and a cleared grid row fixes the denominator.
Both families act on a single integer vector.
-/

namespace OddZetaTwoThirds.Joint

/-- The strict inequality also holds when all the grid row slots are used. -/
theorem row_budget {r n l : ℕ} (hr : 0 < r) (hl : 4 * l ≤ r) :
    2 * (l * (2000 * r * n + 1) + r * (384 * r * n)) < r * (2000 * r * n + 1) := by
  have h₁ := Nat.mul_le_mul_right (2000 * r * n + 1) hl
  rw [mul_assoc 4 l] at h₁
  have hslots : 4 * (384 * r * n) < 2000 * r * n + 1 := by
    rw [mul_assoc 384 r n, mul_assoc 2000 r n]
    omega
  have h₂ := Nat.mul_lt_mul_of_pos_left hslots hr
  rw [mul_left_comm r 4] at h₂
  omega

section Matrix

variable {r l N T : ℕ}

private def block (J : Fin l → Fin r → ℤ) (A : Fin r → Fin T → Fin N → ℤ) :
    ((Fin l × Fin N) ⊕ (Fin r × Fin T)) → Fin r × Fin N → ℤ
  | .inl (i, j), (b, k) => if k = j then J i b else 0
  | .inr (b, t), (c, j) => if c = b then A b t j else 0

variable (J : Fin l → Fin r → ℤ) (A : Fin r → Fin T → Fin N → ℤ)

private theorem block_bound {H : ℤ} (hH : 0 ≤ H)
    (hJ : ∀ i b, |J i b| ≤ H) (hA : ∀ b t j, |A b t j| ≤ H) :
    ∀ p c, |block J A p c| ≤ H := by
  rintro (⟨i, j⟩ | ⟨b, t⟩) ⟨c, k⟩
  · by_cases e : k = j
    · simpa [block, e] using hJ i c
    · simpa [block, e] using hH
  · by_cases e : c = b
    · simpa [block, e] using hA b t k
    · simpa [block, e] using hH

private theorem elimination_row (u : Fin r × Fin N → ℤ) (i : Fin l) (j : Fin N) :
    (∑ p, block J A (.inl (i, j)) p * u p) = ∑ b, J i b * u (b, j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [block]
  · intro k _ hkj
    simp [block, hkj]

private theorem grid_row (u : Fin r × Fin N → ℤ) (b : Fin r) (t : Fin T) :
    (∑ p, block J A (.inr (b, t)) p * u p) = ∑ j, A b t j * u (b, j) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [block]
  · intro c _ hcb
    simp [block, hcb]

end Matrix

/-- Solve all rows, with exactly `384 * r * n` available slots per denominator. -/
theorem exists_coefficients {r n l : ℕ} (hr : 0 < r) (hl : 4 * l ≤ r)
    (J : Fin l → Fin r → ℤ)
    (A : Fin r → Fin (384 * r * n) → Fin (2000 * r * n + 1) → ℤ)
    {H : ℤ} (hH : 0 ≤ H) (hJ : ∀ i b, |J i b| ≤ H) (hA : ∀ b t j, |A b t j| ≤ H) :
    ∃ g : Fin r → Fin (2000 * r * n + 1) → ℤ, g ≠ 0 ∧
      (∀ i j, ∑ b, J i b * g b j = 0) ∧
      (∀ b t, ∑ j, A b t j * g b j = 0) ∧
      ∀ b j, |g b j| ≤ 4 * ((r * (2000 * r * n + 1) : ℕ) : ℤ) * H + 1 := by
  let N := 2000 * r * n + 1
  let T := 384 * r * n
  have hd : 2 * Fintype.card ((Fin l × Fin N) ⊕ (Fin r × Fin T)) <
      Fintype.card (Fin r × Fin N) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact row_budget (n := n) hr hl
  obtain ⟨u, hu, hk, hb⟩ :=
    bx01_small_kernel (block J A) hH (block_bound J A hH hJ hA) hd
  refine ⟨fun b j => u (b, j), ?_, ?_, ?_, ?_⟩
  · intro hz
    apply hu
    funext p
    rcases p with ⟨b, j⟩
    exact congrFun (congrFun hz b) j
  · intro i j
    exact (elimination_row J A u i j).symm.trans (hk (.inl (i, j)))
  · intro b t
    exact (grid_row J A u b t).symm.trans (hk (.inr (b, t)))
  · intro b j
    simpa only [Fintype.card_prod, Fintype.card_fin] using hb (b, j)

/-- Pad shorter lists of cleared grid equations by zero and restrict back to the
original row indices after choosing the common vector. -/
theorem exists_padded_coefficients {r n l : ℕ} (hr : 0 < r) (hl : 4 * l ≤ r)
    (J : Fin l → Fin r → ℤ) (rows : Fin r → ℕ) (hrows : ∀ b, rows b ≤ 384 * r * n)
    (A : ∀ b, Fin (rows b) → Fin (2000 * r * n + 1) → ℤ)
    {H : ℤ} (hH : 0 ≤ H) (hJ : ∀ i b, |J i b| ≤ H) (hA : ∀ b t j, |A b t j| ≤ H) :
    ∃ g : Fin r → Fin (2000 * r * n + 1) → ℤ, g ≠ 0 ∧
      (∀ i j, ∑ b, J i b * g b j = 0) ∧
      (∀ b t, ∑ j, A b t j * g b j = 0) ∧
      ∀ b j, |g b j| ≤ 4 * ((r * (2000 * r * n + 1) : ℕ) : ℤ) * H + 1 := by
  let P : Fin r → Fin (384 * r * n) → Fin (2000 * r * n + 1) → ℤ :=
    fun b t j => if ht : t.val < rows b then A b ⟨t.val, ht⟩ j else 0
  have hp : ∀ b t j, |P b t j| ≤ H := by
    intro b t j
    by_cases ht : t.val < rows b
    · simpa [P, ht] using hA b ⟨t.val, ht⟩ j
    · simpa [P, ht] using hH
  obtain ⟨g, hg, he, hk, hb⟩ := exists_coefficients (n := n) hr hl J P hH hJ hp
  refine ⟨g, hg, he, ?_, hb⟩
  intro b t
  let s : Fin (384 * r * n) := ⟨t.val, lt_of_lt_of_le t.isLt (hrows b)⟩
  simpa [P, s, t.isLt] using hk b s

end OddZetaTwoThirds.Joint
