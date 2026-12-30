import CollatzDeltaOne.ShortCut.Prefix.Spine.Horizon

/-! Compare a finite shortcut tree at 4 with ordinary orbits reaching 1. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open CollatzAP CollatzDensity
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem shortcut_cost (n : ℕ) :
    ∃ r : ℕ, r ≤ 2 ∧ ordinaryOrbit r n = H n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, by decide, by simp [ordinaryOrbit, C, H, he]⟩
  · have hc : C n = 3*n+1 := by simp [C, he]
    have hh : C (3*n+1) = (3*n+1)/2 := by unfold C; split <;> omega
    exact ⟨2, le_rfl, by simp [ordinaryOrbit, hc, hh, H, he]⟩

theorem orbit_cost (t n : ℕ) :
    ∃ k : ℕ, k ≤ 2*t ∧ ordinaryOrbit k n = orbit t n := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨k,hk,he⟩ := ih
    obtain ⟨r,hr,hs⟩ := shortcut_cost (orbit t n)
    refine ⟨r+k, by omega, ?_⟩
    rw [ordinaryOrbit_add, he, orbit_succ]
    exact hs

/-- A layer j < D costs at most 2j steps to reach 4 and two to reach 1. -/
theorem tree_witness {D X T n : ℕ} (hn : n ∈ Inverse.treePrefix D)
    (hx : n ≤ X) (ht : 2*D ≤ T) : n ∈ witnessed X T := by
  obtain ⟨j,hj,hl⟩ := (Inverse.mem_prefix_iff D n).mp hn
  obtain ⟨k,hk,he⟩ := orbit_cost j n
  apply (mem_witnessed X T n).mpr
  refine ⟨Finset.mem_Icc.mpr ⟨Inverse.layer_positive hl,hx⟩, 2+k,
    Finset.mem_range.mpr (by omega), ?_⟩
  rw [ordinaryOrbit_add, he, (Inverse.mem_layer_iff j n).mp hl] <;> rfl

theorem tree_cutoff {D n : ℕ} (hn : n ∈ Inverse.treePrefix D) : n ≤ 2^(D+1) := by
  obtain ⟨j,hj,hl⟩ := (Inverse.mem_prefix_iff D n).mp hn
  simp only [Inverse.layer, Finset.mem_filter, Finset.mem_Icc] at hl
  calc
    n ≤ 4 * 2^j := hl.1.2
    _ = 2^(j+2) := by rw [pow_add]; ring
    _ ≤ 2^(D+1) := Nat.pow_le_pow_right (by decide) (by omega)

theorem tree_hit {D n : ℕ} (hn : n ∈ Inverse.treePrefix D) : hit n := by
  obtain ⟨j,_,hl⟩ := (Inverse.mem_prefix_iff D n).mp hn
  exact (Inverse.mem_success_iff n).mpr (Or.inr (Or.inr ⟨j,hl⟩))

private theorem ordinary_bound (k n : ℕ) : n ≤ 2^k * ordinaryOrbit k n := by
  induction k with
  | zero => simp [ordinaryOrbit]
  | succ k ih =>
    have step (x : ℕ) : x ≤ 2*C x := by unfold C; split <;> omega
    calc
      n ≤ 2^k * ordinaryOrbit k n := ih
      _ ≤ 2^k * (2*C (ordinaryOrbit k n)) := Nat.mul_le_mul_left _ (step _)
      _ = 2^(k+1) * ordinaryOrbit (k+1) n := by rw [pow_succ, mul_assoc] <;> rfl

/-- A fixed ordinary horizon can cover at most the first 2^T starts. -/
theorem witness_size {X T : ℕ} : allStarts X T ≤ 2^T := by
  have hs : witnessed X T ⊆ Finset.Icc 1 (2^T) := by
    intro n hn
    obtain ⟨hx,k,hk,he⟩ := (mem_witnessed X T n).mp hn
    have hu := ordinary_bound k n
    rw [he, mul_one] at hu
    have hkt : k ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
      hu.trans (Nat.pow_le_pow_right (by decide) hkt)⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  unfold allStarts
  omega

end CollatzDeltaOne.ShortCut.Prefix
