import CollatzDeltaOne.Single.Prefix.Spine.Flux

/-! A dyadic upper bound for the reciprocal mass below a size cutoff.
The same initial allowance works at every depth of the inverse tree. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem budget_hits_mono {a b : ℕ} (h : a ≤ b) :
    Inverse.hits a ⊆ Inverse.hits b := by
  intro n hn
  obtain ⟨ha, hp⟩ := (mem_hits a n).mp hn
  exact (mem_hits b n).mpr ⟨ha.trans h, hp⟩

private theorem budget_low_le {b x : ℕ} (t : ℕ) (hb : b ≤ x) :
    low b t ≤ reciprocal x := by
  unfold low reciprocal
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨ht, hn'⟩ := mem_filter.mp hn
    obtain ⟨j, _, hj⟩ := (Inverse.mem_prefix_iff t n).mp ht
    exact (mem_hits x n).mpr ⟨hn'.trans hb,
      (Inverse.mem_success_iff n).mpr (Or.inr (Or.inr ⟨j, hj⟩))⟩
  · intro n _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg n)

private theorem twice_share (c n : ℝ) : c*n⁻¹ = 2*(c/(2*n)) := by
  rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc c, mul_comm 2, mul_assoc (c*n⁻¹),
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), mul_one]

private theorem budget_step (n : ℕ) (hn : 0 < n) :
    reciprocal (2*n) - reciprocal n ≤ 2 * share (2*n) := by
  let S := Inverse.hits (2*n) \ Inverse.hits n
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : Inverse.hits n ⊆ Inverse.hits (2*n) :=
    budget_hits_mono (by omega)
  have he : reciprocal (2*n) - reciprocal n = ∑ x ∈ S, (x : ℝ)⁻¹ := by
    symm
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff hsub
  have hcard : S.card ≤ (Inverse.hits (2*n)).card := by
    apply card_le_card
    intro x hx
    exact (mem_sdiff.mp hx).1
  calc
    _ = ∑ x ∈ S, (x : ℝ)⁻¹ := he
    _ ≤ ∑ _x ∈ S, (n : ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨hx', hnot⟩ := mem_sdiff.mp hx
      have hhit := ((mem_hits (2*n) x).mp hx').2
      have hnx : n < x := lt_of_not_ge (fun h => hnot ((mem_hits n x).mpr ⟨h, hhit⟩))
      simpa only [one_div] using one_div_le_one_div_of_le hp (Nat.cast_le.mpr hnx.le)
    _ = (S.card : ℝ) * (n : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Inverse.hits (2*n)).card : ℝ) * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (inv_nonneg.mpr hp.le)
    _ = 2 * share (2*n) := by
      rw [hits_count, share, Nat.cast_mul, Nat.cast_ofNat]
      exact twice_share _ _

theorem low_budget {δ : ℝ} (hd : 0 < δ) (ht : Tendsto share atTop (𝓝 δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k b t : ℕ, b ≤ 2^k → low b t ≤ C + 4*δ*(k:ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show δ < 2*δ by rw [two_mul]; exact lt_add_of_pos_right _ hd)))
  have initial (k : ℕ) (hk : k ≤ N) :
      reciprocal (2^k) ≤ reciprocal (2^N) + 4*δ*(k:ℝ) := by
    have hs := budget_hits_mono (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 4*δ*(k:ℝ)))
    unfold reciprocal
    exact sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  have bound (k : ℕ) : reciprocal (2^k) ≤ reciprocal (2^N) + 4*δ*(k:ℝ) := by
    induction k with
    | zero => exact initial 0 (Nat.zero_le _)
    | succ k ih =>
      by_cases hk : k.succ ≤ N
      · exact initial _ hk
      have hpow : k < 2^k := Nat.lt_two_pow_self
      have hu : share (2 * 2^k) < 2*δ := hN (2 * 2^k) (by omega)
      have hs := budget_step (2^k) (by positivity)
      have hinc : 2 * share (2 * 2^k) ≤ 4*δ := by
        calc
          _ ≤ 2*(2*δ) := mul_le_mul_of_nonneg_left hu.le (by norm_num)
          _ = _ := by rw [← mul_assoc, show (2:ℝ)*2 = 4 by norm_num]
      rw [pow_succ' (2:ℕ) k, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      have hnext := sub_le_iff_le_add.mp (hs.trans hinc)
      rw [add_comm (4*δ)] at hnext
      exact hnext.trans (add_le_add ih le_rfl)
  refine ⟨reciprocal (2^N), ?_, ?_⟩
  · unfold reciprocal
    exact sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  · intro k b t hb
    exact (budget_low_le t hb).trans (bound k)

end CollatzDeltaOne.Single.Prefix
