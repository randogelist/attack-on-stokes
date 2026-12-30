import CollatzDeltaOne.GoodPaths.main
import CollatzDeltaOne.Spine.Witness

/-!
The unrestricted prefix limit and an ordinary finite-time witness for
each cutoff. The constant B is common to all cutoffs. The horizon T
can depend on X. No fixed numerical value of B is asserted.
-/
namespace CollatzDeltaOne.GoodPaths
open Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The project count excludes its upper endpoint. -/
theorem prefix_positive :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) :=
  CollatzDeltaOne.GoodPaths.main

private theorem clear_share {m X : ℕ} (hm : 0 < (m:ℝ)) (hx : 0 < X)
    (h : 1 / (m:ℝ) < share X) :
    X ≤ m * (Inverse.hits X).card := by
  rw [hits_count]
  unfold share at h
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hh := (div_lt_div_iff₀ hm hx').mp h
  rw [one_mul, mul_comm _ (m:ℝ)] at hh
  exact_mod_cast hh.le

private theorem first_hit {X : ℕ} (hx : 0 < X) : 1 ≤ (Inverse.hits X).card := by
  have hh : hit 1 := ⟨by decide,0,rfl⟩
  exact Finset.card_pos.mpr ⟨1,(Inverse.mem_hits X 1).mpr ⟨hx,hh⟩⟩

/-- A single positive integer controls every nonempty prefix.
Each hit is counted once, even when it recurs by time T. -/
theorem finite_prefix :
    ∃ B : ℕ, 0 < B ∧ ∀ X : ℕ, 0 < X → ∃ T : ℕ,
      X ≤ B * (witnessed X T).card := by
  obtain ⟨δ,hδ,_,hlim⟩ := prefix_positive
  have ht : Tendsto share atTop (𝓝 δ) := hlim
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : 0 < (m:ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hs : 1 / (m:ℝ) < δ := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hδ] at hm
    rw [mul_comm δ]
    exact hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hs))
  refine ⟨N+m+1, Nat.succ_pos _, ?_⟩
  intro X hx
  obtain ⟨T,hT⟩ := witnessed_eq X
  refine ⟨T, ?_⟩
  rw [hT]
  by_cases hn : N ≤ X
  · exact (clear_share hm0 hx (hN X hn)).trans
      (Nat.mul_le_mul_right _ (show m ≤ N+m+1 by omega))
  · calc
      X ≤ (N+m+1) * 1 := by rw [Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (first_hit hx)

#print axioms CollatzDeltaOne.GoodPaths.prefix_positive
#print axioms CollatzDeltaOne.GoodPaths.finite_prefix

end
end CollatzDeltaOne.GoodPaths
