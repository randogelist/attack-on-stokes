import CollatzDeltaOne.ShortCut.Prefix.Spine.Horizon

/-! A finite dyadic estimate for the reciprocal mass of a set of starts.
Every shell is open at its lower endpoint and closed at its upper one. -/
namespace CollatzDeltaOne.ShortCut.Prefix
set_option autoImplicit false
set_option maxHeartbeats 800000

def under (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter fun n => n ≤ 2^j

noncomputable def ratio (S : Finset ℕ) (j : ℕ) : ℝ :=
  ((under S j).card : ℝ) / ((2:ℝ)^j)

private theorem shell_bound (S : Finset ℕ) (k : ℕ)
    (hs : under S k ⊆ under S (k+1)) :
    (∑ n ∈ under S (k+1) \ under S k, (n:ℝ)⁻¹) ≤
      2 * ratio S (k+1) - ratio S k := by
  let W := under S (k+1) \ under S k
  have hc : (W.card:ℝ) + ((under S k).card:ℝ) = ((under S (k+1)).card:ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  calc
    _ ≤ ∑ _n ∈ W, ((2:ℝ)^k)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hb).1
      have hl : 2^k < n := by
        exact lt_of_not_ge (fun h => ha (Finset.mem_filter.mpr ⟨hnS,h⟩))
      have hr : (2:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast hl.le
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^k) hr
    _ = 2 * ratio S (k+1) - ratio S k := by
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      unfold ratio
      rw [← hc, pow_succ (2:ℝ)]
      field_simp
      <;> ring

/-- Summing the dyadic shells leaves a double contribution at the last
cutoff. The hypothesis excludes the initial singleton at one. -/
theorem reciprocal_bound (S : Finset ℕ) (J : ℕ)
    (hS : ∀ n ∈ S, 1 < n ∧ n ≤ 2^J) :
    (∑ n ∈ S, (n:ℝ)⁻¹) ≤ (∑ j ∈ Finset.range J, ratio S j) + 2 * ratio S J := by
  have aux : ∀ k : ℕ, (∑ n ∈ under S k, (n:ℝ)⁻¹) ≤
      (∑ j ∈ Finset.range k, ratio S j) + 2 * ratio S k := by
    intro k
    induction k with
    | zero =>
      have hz : under S 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hnS,hnle⟩ := Finset.mem_filter.mp hn
        rw [pow_zero] at hnle
        exact (not_lt_of_ge hnle) (hS n hnS).1
      simp [ratio, hz]
    | succ k ih =>
      have hs : under S k ⊆ under S (k+1) := by
        intro n hn
        obtain ⟨hnS,hnle⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hnS,hnle.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩
      have hm : (∑ n ∈ under S (k+1) \ under S k, (n:ℝ)⁻¹) +
          (∑ n ∈ under S k, (n:ℝ)⁻¹) = ∑ n ∈ under S (k+1), (n:ℝ)⁻¹ :=
        Finset.sum_sdiff hs
      rw [← hm, Finset.sum_range_succ]
      exact (add_le_add (shell_bound S k hs) ih).trans_eq (by ring)
  have he : under S J = S := by
    ext n
    rw [under, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h,(hS n h).2⟩⟩
  have hh := aux J
  rw [he] at hh
  exact hh

end CollatzDeltaOne.ShortCut.Prefix
