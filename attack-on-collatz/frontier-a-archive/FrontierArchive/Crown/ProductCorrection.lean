import FrontierArchive.Imports

/-!
Finite products along distinct positive states.

The correction estimate depends only on positivity and distinctness of the
states. It makes no probabilistic or orbit-distribution assumption.
-/

open scoped BigOperators

namespace CollatzHalfHeight

/-- The reciprocal product is largest on the initial segment of the same
cardinality. Maximum removal proves the needed bound without a sorting map. -/
theorem POSITIVE_RECIPROCAL_PRODUCT_BOUND
    (s : Finset ℕ) (hpos : ∀ y ∈ s, 0 < y) :
    (∏ y ∈ s, (1 + 1 / (y : ℝ))) ≤ (s.card : ℝ) + 1 := by
  classical
  suffices h : ∀ k : ℕ, ∀ u : Finset ℕ, u.card = k →
      (∀ y ∈ u, 0 < y) →
      (∏ y ∈ u, (1 + 1 / (y : ℝ))) ≤ (u.card : ℝ) + 1 by
    exact h s.card s rfl hpos
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro u hcard hpositive
      by_cases hu : u = ∅
      · subst u
        simp
      · have hne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
        let a : ℕ := u.max' hne
        have ha : a ∈ u := Finset.max'_mem u hne
        have haPos : 0 < a := hpositive a ha
        have hsub : u ⊆ Finset.Icc 1 a := by
          intro y hy
          apply Finset.mem_Icc.mpr
          constructor
          · exact hpositive y hy
          · exact Finset.le_max' u y hy
        have hCardLe : u.card ≤ a := by
          have hc := Finset.card_le_card hsub
          simpa using hc
        have hEraseCard : (u.erase a).card + 1 = u.card :=
          Finset.card_erase_add_one ha
        have hEraseSmall : (u.erase a).card < k := by omega
        have hErasePositive : ∀ y ∈ u.erase a, 0 < y := by
          intro y hy
          exact hpositive y (Finset.mem_erase.mp hy).2
        have hInd := ih (u.erase a).card hEraseSmall (u.erase a)
          rfl hErasePositive
        have hEraseCardReal : ((u.erase a).card : ℝ) + 1 =
            (u.card : ℝ) := by
          exact_mod_cast hEraseCard
        rw [hEraseCardReal] at hInd
        have haReal : (0 : ℝ) < (a : ℝ) := by exact_mod_cast haPos
        have hCardReal : (u.card : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast hCardLe
        have hRatio : (u.card : ℝ) / (a : ℝ) ≤ 1 :=
          (div_le_one haReal).mpr hCardReal
        have hFactor : (0 : ℝ) ≤ 1 + 1 / (a : ℝ) := by positivity
        have hDecompose :
            (∏ y ∈ u, (1 + 1 / (y : ℝ))) =
              (1 + 1 / (a : ℝ)) *
                ∏ y ∈ u.erase a, (1 + 1 / (y : ℝ)) := by
          calc
            (∏ y ∈ u, (1 + 1 / (y : ℝ))) =
                ∏ y ∈ insert a (u.erase a), (1 + 1 / (y : ℝ)) := by
                  rw [Finset.insert_erase ha]
            _ = _ := by rw [Finset.prod_insert (by simp)]
        rw [hDecompose]
        calc
          (1 + 1 / (a : ℝ)) *
              (∏ y ∈ u.erase a, (1 + 1 / (y : ℝ))) ≤
              (1 + 1 / (a : ℝ)) * (u.card : ℝ) :=
                mul_le_mul_of_nonneg_left hInd hFactor
          _ = (u.card : ℝ) + (u.card : ℝ) / (a : ℝ) := by ring
          _ ≤ (u.card : ℝ) + 1 := add_le_add (le_refl (u.card : ℝ)) hRatio

/-- Squaring each Collatz correction costs at most one reciprocal factor. -/
theorem correction_factor_square_le (y : ℕ) (hy : 0 < y) :
    (1 + 1 / (3 * (y : ℝ))) ^ 2 ≤ 1 + 1 / (y : ℝ) := by
  have hyReal : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hyOne : (1 : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast (show 1 ≤ y by omega)
  have hZero : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
  have hOne : (1 : ℝ) / (y : ℝ) ≤ 1 :=
    (div_le_one hyReal).mpr hyOne
  have hSquare := mul_le_mul_of_nonneg_left hOne hZero
  have hRewrite : (1 : ℝ) / (3 * (y : ℝ)) =
      (1 / (y : ℝ)) / 3 := by
    field_simp [ne_of_gt hyReal] <;> ring
  rw [hRewrite]
  nlinarith

theorem correction_square_le_reciprocal_product
    (s : Finset ℕ) (hpos : ∀ y ∈ s, 0 < y) :
    (∏ y ∈ s, (1 + 1 / (3 * (y : ℝ)))) ^ 2 ≤
      ∏ y ∈ s, (1 + 1 / (y : ℝ)) := by
  classical
  revert hpos
  induction s using Finset.induction_on with
  | empty =>
      intro hpos
      simp
  | @insert a s ha ih =>
      intro hpos
      have hpa : 0 < a := hpos a (Finset.mem_insert_self a s)
      have hps : ∀ y ∈ s, 0 < y := by
        intro y hy
        exact hpos y (Finset.mem_insert_of_mem hy)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_pow]
      exact mul_le_mul (correction_factor_square_le a hpa) (ih hps)
        (sq_nonneg _) (by positivity)

theorem FINITE_CORRECTION_SQUARE_BOUND
    (s : Finset ℕ) (hpos : ∀ y ∈ s, 0 < y) :
    (∏ y ∈ s, (1 + 1 / (3 * (y : ℝ)))) ^ 2 ≤
      (s.card : ℝ) + 1 := by
  exact (correction_square_le_reciprocal_product s hpos).trans
    (POSITIVE_RECIPROCAL_PRODUCT_BOUND s hpos)

theorem FINITE_CORRECTION_BOUND
    (s : Finset ℕ) (hpos : ∀ y ∈ s, 0 < y) :
    (∏ y ∈ s, (1 + 1 / (3 * (y : ℝ)))) ≤
      Real.sqrt ((s.card : ℝ) + 1) := by
  have hBound := FINITE_CORRECTION_SQUARE_BOUND s hpos
  have hsqrtNonneg := Real.sqrt_nonneg ((s.card : ℝ) + 1)
  have hsqrtSquare : Real.sqrt ((s.card : ℝ) + 1) ^ 2 =
      (s.card : ℝ) + 1 := Real.sq_sqrt (by positivity)
  by_contra hNot
  have hStrict : Real.sqrt ((s.card : ℝ) + 1) <
      ∏ y ∈ s, (1 + 1 / (3 * (y : ℝ))) := lt_of_not_ge hNot
  have hSum : 0 <
      (∏ y ∈ s, (1 + 1 / (3 * (y : ℝ)))) +
        Real.sqrt ((s.card : ℝ) + 1) := by linarith
  have hProduct := mul_pos (sub_pos.mpr hStrict) hSum
  nlinarith

end CollatzHalfHeight
