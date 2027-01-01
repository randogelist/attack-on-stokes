import CollatzDeltaOne.JointCharges.Spine.Amplification

/-! Exact positive-start and zero-based progression conventions. -/
namespace CollatzDeltaOne.JointCharges
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem reach_step (x : ℕ) : reachesOne (step x) ↔ reachesOne x := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t+1, by rw [Function.iterate_succ_apply, ht]⟩
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      change x = 1 at ht
      subst x
      exact ⟨2, rfl⟩
    | succ t =>
      rw [Function.iterate_succ_apply] at ht
      exact ⟨t, ht⟩

theorem odd_iff (j : ℕ) : reachesOne (2*j+1) ↔ reachesOne (3*j+2) := by
  have he : step (step (2*j+1)) = 3*j+2 := by
    have hs : step (2*j+1) = 2*(3*j+2) := by unfold step; split <;> omega
    rw [hs]
    unfold step
    split <;> omega
  exact (reach_step (2*j+1)).symm.trans
    ((reach_step (step (2*j+1))).symm.trans (by rw [he]))

/-- At j=0 the short cycle supplies the forward implication. -/
theorem progression_odds (n : ℕ) : apCount 3 2 n = (odds (2*n)).card := by
  let s := (range n).filter (fun j => reachesOne (3*j+2))
  let f : ℕ → ℕ := fun j => 2*j+1
  have hi : Function.Injective f := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have he : s.image f = odds (2*n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      obtain ⟨hjn, hr⟩ := mem_filter.mp hj
      have h := mem_range.mp hjn
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by change 1 ≤ 2*j+1; omega, by change 2*j+1 ≤ 2*n; omega⟩,
        ⟨j, rfl⟩, (odd_iff j).mpr hr⟩
    · intro hx
      obtain ⟨hx', ⟨j, hj⟩, hr⟩ := mem_filter.mp hx
      subst x
      have h := (mem_Icc.mp hx').2
      exact mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_range.mpr (by omega), (odd_iff j).mp hr⟩, rfl⟩
  exact (card_image_of_injective s hi).symm.trans (congrArg Finset.card he)

theorem progression_lower {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K)
    (n : ℕ) (hn : 1 ≤ n) :
    3 * (2*n+1) ≤ 2 * (K * apCount 3 2 n) := by
  rw [progression_odds]
  exact finite_odds hk h _ (by omega)

/-- The last factor is the proportion in the progression never reaching one. -/
def defectAt (n : ℕ) : ℝ :=
  ((count n : ℝ) / n)^2 * (1 - (apCount 3 2 n : ℝ) / n)

theorem defect_limit {δ : ℝ} (ha : AllProgressions δ) :
    Tendsto defectAt atTop (𝓝 (δ^2 * (1-δ))) := by
  have h := inclusive ha
  unfold HasDensity at h
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact (h.pow 2).mul (h1.sub (ha 3 2 (by decide)))

theorem defect_control {δ r : ℝ} (hr : 0 < r) (hl : r ≤ δ) (hu : δ ≤ 1) :
    δ^2 * (1-δ) ≤ 1-δ ∧ 1-δ ≤ (δ^2 * (1-δ)) / r^2 := by
  have hn := sub_nonneg.mpr hu
  have hp := hr.le.trans hl
  have hhi : δ^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hp hu 2
  have hlo : r^2 ≤ δ^2 := pow_le_pow_left₀ hr.le hl 2
  constructor
  · simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hhi hn
  · apply (le_div_iff₀ (pow_pos hr 2)).mpr
    rw [mul_comm (1-δ)]
    exact mul_le_mul_of_nonneg_right hlo hn

end
end CollatzDeltaOne.JointCharges
