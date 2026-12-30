import CollatzDeltaOne.Single.Prefix.Spine.Flux

/-! Every start in the truncated inverse tree has a bounded ordinary
witness. On the shell from b to 2*b each reciprocal costs at most 1/b. -/
namespace CollatzDeltaOne.Single.Prefix
open CollatzAP Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem shell_shortcut_step (n : ℕ) :
    ∃ k : ℕ, k ≤ 2 ∧ CollatzDensity.ordinaryOrbit k n = H n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by decide, by simp [CollatzDensity.ordinaryOrbit, CollatzDensity.C, H, he]⟩
  · have hc : CollatzDensity.C n = 3*n+1 := by simp [CollatzDensity.C, he]
    have hc' : CollatzDensity.C (3*n+1) = (3*n+1)/2 := by
      unfold CollatzDensity.C
      split <;> omega
    exact ⟨2, le_rfl, by simp [CollatzDensity.ordinaryOrbit, hc, hc', H, he]⟩

private theorem shell_shortcut_time (j n : ℕ) :
    ∃ k : ℕ, k ≤ 2*j ∧ CollatzDensity.ordinaryOrbit k n = orbit j n := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ j ih =>
    obtain ⟨k,hk,he⟩ := ih
    obtain ⟨r,hr,hu⟩ := shell_shortcut_step (orbit j n)
    refine ⟨r+k, by omega, ?_⟩
    rw [CollatzDensity.ordinaryOrbit_add, he, orbit_succ]
    exact hu

private theorem shell_prefix_witness {n t X T : ℕ}
    (hn : n ∈ Inverse.treePrefix (t+1)) (hx : n ≤ X) (ht : 2*t+2 ≤ T) :
    n ∈ witnessed X T := by
  obtain ⟨j,hj,hmem⟩ := (Inverse.mem_prefix_iff (t+1) n).mp hn
  obtain ⟨k,hk,he⟩ := shell_shortcut_time j n
  have hit4 := he.trans ((Inverse.mem_layer_iff j n).mp hmem)
  refine (mem_witnessed X T n).mpr
    ⟨mem_Icc.mpr ⟨Inverse.layer_positive hmem, hx⟩, 2+k, mem_range.mpr (by omega), ?_⟩
  rw [CollatzDensity.ordinaryOrbit_add, hit4] <;> rfl

theorem low_step (b t X T : ℕ) (hb : 0 < b) (hx : 2*b ≤ X) (ht : 2*t+2 ≤ T) :
    low (2*b) (t+1) ≤ low b (t+1) + ((witnessed X T).card : ℝ) / (b:ℝ) := by
  let A := (Inverse.treePrefix (t+1)).filter (fun n => n ≤ b)
  let B := (Inverse.treePrefix (t+1)).filter (fun n => n ≤ 2*b)
  let S := B \ A
  have sub : A ⊆ B := by
    intro n hn
    obtain ⟨hm,hu⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hm, by omega⟩
  have hs : S ⊆ witnessed X T := by
    intro n hn
    obtain ⟨hm,hu⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    exact shell_prefix_witness hm (hu.trans hx) ht
  have hm : low (2*b) (t+1) - low b (t+1) = ∑ n ∈ S, (n:ℝ)⁻¹ := by
    symm
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff sub
  rw [add_comm (low b (t+1)), ← sub_le_iff_le_add, hm]
  calc
    _ ≤ ∑ _n ∈ S, (b:ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨hnB,hnA⟩ := mem_sdiff.mp hn
      have hbn : b < n := by
        by_contra! hle
        exact hnA (mem_filter.mpr ⟨(mem_filter.mp hnB).1, hle⟩)
      exact inv_anti₀ (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hbn.le)
    _ = (S.card:ℝ) / (b:ℝ) := by rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
      (Nat.cast_nonneg b)

end CollatzDeltaOne.Single.Prefix
