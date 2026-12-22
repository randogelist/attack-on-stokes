import URHConditional.Spine.S01.main

/-! Two-coordinate directions for the frozen integer criterion. -/
set_option autoImplicit false
namespace URHConditional.S01Core

private def pairWeight (i : ℕ) : ℚ := 11 + 2 * (i : ℚ)

/-- Propagate both one-step comparisons without division by a sample. -/
private theorem pair_chain (s : ℕ → ℚ) (m : ℕ)
    (step : ∀ i : ℕ, i + 1 < m →
      s i ≤ s (i+1) ∧ pairWeight i * s (i+1) ≤ pairWeight (i+1) * s i)
    (i j : ℕ) : i ≤ j → j < m →
      s i ≤ s j ∧ pairWeight i * s j ≤ pairWeight j * s i := by
  induction j with
  | zero =>
    intro h _
    have hi : i = 0 := by omega
    subst i
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    intro h hj
    by_cases he : i = j + 1
    · subst i
      exact ⟨le_rfl, le_rfl⟩
    have old := ih (by omega) (by omega)
    have jump := step j hj
    have pos (k : ℕ) : 0 < pairWeight k := by unfold pairWeight; positivity
    refine ⟨old.1.trans jump.1, ?_⟩
    apply le_of_mul_le_mul_left _ (pos j)
    calc
      _ = pairWeight i * (pairWeight j * s (j+1)) := by ring
      _ ≤ pairWeight i * (pairWeight (j+1) * s j) :=
        mul_le_mul_of_nonneg_left jump.2 (pos i).le
      _ = pairWeight (j+1) * (pairWeight i * s j) := by ring
      _ ≤ pairWeight (j+1) * (pairWeight j * s i) :=
        mul_le_mul_of_nonneg_left old.2 (pos (j+1)).le
      _ = _ := by ring

/-- After clearing denominators the determinant factors into two
nonnegative differences. -/
private theorem pair_minor (s : ℕ → ℚ) (m : ℕ)
    (step : ∀ i : ℕ, i + 1 < m →
      s i ≤ s (i+1) ∧ pairWeight i * s (i+1) ≤ pairWeight (i+1) * s i)
    (pos : ∀ i, 0 < s i) (i j : ℕ) (hi : i < m) (hj : j < m) :
    ((s i + s j) / (11 + (i : ℚ) + (j : ℚ)))^2 ≤
      ((s i + s i) / (11 + (i : ℚ) + (i : ℚ))) *
      ((s j + s j) / (11 + (j : ℚ) + (j : ℚ))) := by
  have oriented (a b : ℕ) (hab : a ≤ b) (hbm : b < m) :
      0 ≤ (pairWeight b * s a - pairWeight a * s b) *
        (pairWeight b * s b - pairWeight a * s a) := by
    obtain ⟨h1,h2⟩ := pair_chain s m step a b hab hbm
    have hw : pairWeight a ≤ pairWeight b := by
      unfold pairWeight
      have hh : (a : ℚ) ≤ b := by exact_mod_cast hab
      linarith only [hh]
    have h3 := mul_le_mul hw h1 (pos a).le
      (show 0 ≤ pairWeight b by unfold pairWeight; positivity)
    exact mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
  rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
    ← sub_nonneg]
  rcases le_total i j with hij | hji
  · have h := oriented i j hij hj
    unfold pairWeight at h
    exact h.trans (le_of_eq (by ring))
  · have h := oriented j i hji hi
    unfold pairWeight at h
    exact h.trans (le_of_eq (by ring))

private theorem pair_square (a b d x y : ℚ) (ha : 0 < a) (det : b^2 ≤ a*d) :
    0 ≤ x*a*x + x*b*y + (y*b*x + y*d*y) := by
  apply le_of_mul_le_mul_left _ ha
  have h := mul_nonneg (sub_nonneg.mpr det) (sq_nonneg y)
  rw [mul_zero]
  exact (add_nonneg (sq_nonneg (a*x + b*y)) h).trans (le_of_eq (by ring))

/-- Every integer vector supported on at most two indices satisfies
the original nonnegative block condition under the indicated sample bounds. -/
theorem pair_block_nonneg (c : Code) (m : ℕ)
    (hstep : ∀ i : ℕ, i+1 < m →
      sample c (2*m) i ≤ sample c (2*m) (i+1) ∧
      (11 + 2 * (i : ℚ)) * sample c (2*m) (i+1) ≤
        (11 + 2 * ((i : ℚ) + 1)) * sample c (2*m) i)
    (hpos : ∀ i : ℕ, 0 < sample c (2*m) i)
    (w : Fin m → ℤ) (i j : Fin m) (hs : ∀ k, k ≠ i → k ≠ j → w k = 0) :
    0 ≤ block c (2*m) (fun k => (w k : ℚ)) := by
  let s := sample c (2*m)
  let A (a b : ℕ) : ℚ := (s a + s b) / (11 + (a : ℚ) + (b : ℚ))
  let G (a b : Fin m) := grid c (2*m) a.val b.val
  let F (a b : Fin m) := (w a : ℚ) * G a b * (w b : ℚ)
  let S : Finset (Fin m) := {i,j}
  have outside (k : Fin m) (hk : k ∉ S) : w k = 0 :=
    hs k (fun e => hk (by simp [S, e])) (fun e => hk (by simp [S, e]))
  have row (l : Fin m) : (∑ k : Fin m, F l k) = ∑ k ∈ S, F l k := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro k _ h
    simp [F, outside k h]
  have cut : block c (2*m) (fun k => (w k : ℚ)) = ∑ l ∈ S, ∑ k ∈ S, F l k := by
    change (∑ l : Fin m, ∑ k : Fin m, F l k) = _
    simp_rw [row]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro l _ h
    simp [F, outside l h]
  have ad (k : Fin m) : 0 < A k.val k.val :=
    div_pos (add_pos (hpos k.val) (hpos k.val)) (by positivity)
  have diag (k : Fin m) : A k.val k.val ≤ G k k := by
    dsimp only [G, grid, A, s]
    rw [if_pos rfl]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have gp (k : Fin m) : 0 < G k k := (ad k).trans_le (diag k)
  rw [cut]
  by_cases he : i = j
  · subst j
    simp only [S, Finset.insert_eq_of_mem (Finset.mem_singleton_self i), Finset.sum_singleton]
    dsimp only [F]
    rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (gp i).le
  · have hn : i ∉ ({j} : Finset (Fin m)) := by simpa using he
    simp only [S, Finset.sum_insert hn, Finset.sum_singleton]
    have hij : i.val ≠ j.val := fun e => he (Fin.ext e)
    have cross : G i j = A i.val j.val := by
      simp only [G, grid, if_neg hij, add_zero, A, s]
    have back : G j i = G i j := by
      rw [cross]
      simp only [G, grid, if_neg (Ne.symm hij), add_zero, A, s]
      rw [add_comm (sample c (2*m) j.val) (sample c (2*m) i.val),
        add_right_comm (11 : ℚ) (j.val : ℚ) (i.val : ℚ)]
    have step : ∀ a : ℕ, a+1 < m →
        s a ≤ s (a+1) ∧ pairWeight a * s (a+1) ≤ pairWeight (a+1) * s a := by
      intro a ha
      simpa only [s, pairWeight, Nat.cast_add, Nat.cast_one] using hstep a ha
    have det : G i j ^ 2 ≤ G i i * G j j := by
      rw [cross]
      exact (pair_minor s m step hpos i.val j.val i.isLt j.isLt).trans
        (mul_le_mul (diag i) (diag j) (ad j).le (gp i).le)
    dsimp only [F]
    rw [back]
    exact pair_square _ _ _ _ _ (gp i) det

end URHConditional.S01Core

#print axioms URHConditional.S01Core.pair_block_nonneg
