import CollatzPrefixCount.Spine.Short

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ConditionalClosure.Reciprocal20

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Finite dyadic covering with no convergence assumption. -/
theorem slow_mass_of_shell {K : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hs : ∀ j : ℕ, (∑ y ∈ (Finset.Ico (2^j) (2^(j+1))).filter (slow K), (y : ℝ)⁻¹) ≤
      W * ((2 : ℝ) ^ (-(5004 / 100000 : ℝ))) ^ j) :
    ∃ C : ℝ, 0 ≤ C ∧ SlowMass K C := by
  let a : ℝ := 5004 / 100000
  let q : ℝ := (2 : ℝ) ^ (-a)
  have ha : 0 < a := by norm_num [a]
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-a)
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos ha)
  let D := W / (1 - q)
  have hD : 0 ≤ D := div_nonneg hW (sub_nonneg.mpr hq1.le)
  have he : D * (1 - q) = W := div_mul_cancel₀ W (sub_pos.mpr hq1).ne'
  refine ⟨D / q, div_nonneg hD hq.le, ?_⟩
  intro Y X hY
  let S := fun j : ℕ => (Finset.Icc (2 ^ j) X).filter (slow K)
  have sweep : ∀ n j : ℕ, X < 2 ^ (j + n) →
      (∑ y ∈ S j, (y : ℝ)⁻¹) ≤ D * q ^ j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      have hz : S j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
        exact (not_le_of_gt hj) (hl.trans hu)
      rw [hz, Finset.sum_empty]
      exact mul_nonneg hD (pow_nonneg hq.le j)
    | succ n ih =>
      intro j hj
      let B := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (slow K)
      have hsub : S j ⊆ B ∪ S (j + 1) := by
        intro y hy
        obtain ⟨hm, hslow⟩ := Finset.mem_filter.mp hy
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
        apply Finset.mem_union.mpr
        rcases lt_or_ge y (2 ^ (j + 1)) with ht | ht
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl, ht⟩, hslow⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, hu⟩, hslow⟩)
      have hd : Disjoint B (S (j + 1)) := by
        apply Finset.disjoint_left.mpr
        intro y h1 h2
        have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        exact (not_le_of_gt hlt) hle
      have hi : X < 2 ^ (j + 1 + n) := by
        rw [show j + 1 + n = j + n.succ by omega]
        exact hj
      calc
        _ ≤ ∑ y ∈ B ∪ S (j + 1), (y : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => inv_nonneg.mpr (Nat.cast_nonneg y))
        _ = (∑ y ∈ B, (y : ℝ)⁻¹) + ∑ y ∈ S (j + 1), (y : ℝ)⁻¹ :=
          Finset.sum_union hd
        _ ≤ W * q ^ j + D * q ^ (j + 1) := add_le_add (hs j) (ih (j + 1) hi)
        _ = D * q ^ j := by rw [pow_succ, ← he]; ring
  let J := Nat.log 2 Y
  have hlow : 2 ^ J ≤ Y := Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
  have hhigh : Y < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Y
  have hsub : slowSites K Y X ⊆ S J := by
    intro y hy
    obtain ⟨hm, hslow⟩ := Finset.mem_filter.mp hy
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow.trans hl.le, hu⟩, hslow⟩
  have hX : X < 2 ^ (J + (Nat.log 2 X + 1)) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hqY : q ^ (J + 1) ≤ (Y : ℝ) ^ (-a) := by
    have hu : (Y : ℝ) ≤ (2 : ℝ) ^ (J + 1) := by exact_mod_cast hhigh.le
    have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    unfold q
    rw [← Real.rpow_mul_natCast h2, mul_comm (-a), Real.rpow_natCast_mul h2,
      Real.rpow_neg (pow_nonneg h2 _), Real.rpow_neg hy.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_le_rpow hy.le hu ha.le)
  calc
    _ ≤ ∑ y ∈ S J, (y : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _ _ => inv_nonneg.mpr (Nat.cast_nonneg y))
    _ ≤ D * q ^ J := sweep _ J hX
    _ = (D / q) * q ^ (J + 1) := by
      rw [pow_succ, ← mul_assoc, mul_right_comm (D / q), div_mul_cancel₀ _ hq.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hqY (div_nonneg hD hq.le)

end ConditionalClosure.Reciprocal20
end
