import CollatzDeltaOne.Single.Prefix.Spine.Count

/-! No search for the time is needed in the finite prefix test. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter
set_option autoImplicit false
set_option maxHeartbeats 900000

def deadline (X : ℕ) : ℕ := 128 * Nat.log 2 X

def test (M X : ℕ) : Bool :=
  decide (X ≤ M * (witnessed X (deadline X)).card)

theorem test_iff (M X : ℕ) : test M X = true ↔ X ≤ M * (witnessed X (deadline X)).card := by
  simp [test]

theorem witnesses_mono (X : ℕ) {s t : ℕ} (h : s ≤ t) :
    witnessed X s ⊆ witnessed X t := by
  intro n hn
  obtain ⟨hi,k,hk,he⟩ := (mem_witnessed X s n).mp hn
  exact (mem_witnessed X t n).mpr ⟨hi,k,Finset.mem_range.mpr
    ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ h)),he⟩

/-- Absorb the finite initial interval without increasing the clock. -/
theorem tests_of_rate {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ X : ℕ in atTop, δ * (X:ℝ) / 64 ≤ ((witnessed X (deadline X)).card : ℝ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, test M X = true := by
  have hs : ∀ᶠ X : ℕ in atTop, (δ/64) * (X:ℝ) ≤ ((witnessed X (deadline X)).card:ℝ) := by
    filter_upwards [h] with X hx
    rw [div_mul_eq_mul_div]
    exact hx
  obtain ⟨M,hm,hM⟩ := counts_of_slope deadline (a := δ/64) (div_pos hd (by norm_num)) hs
  exact ⟨M,hm,fun X => (test_iff M X).mpr (hM X)⟩

/-- A single deadline for the largest prefix works on every smaller prefix. -/
theorem common_time {M : ℕ} (h : ∀ X : ℕ, test M X = true) (X Y : ℕ) (hy : Y ≤ X) :
    Y ≤ M * (witnessed Y (deadline X)).card := by
  by_cases hz : Y = 0
  · subst Y
    exact Nat.zero_le _
  have he : Nat.log 2 Y ≤ Nat.log 2 X :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_log_le_self 2 hz).trans hy)
  have hs : deadline Y ≤ deadline X := Nat.mul_le_mul_left 128 he
  exact ((test_iff M Y).mp (h Y)).trans
    (Nat.mul_le_mul_left M (Finset.card_le_card (witnesses_mono Y hs)))

end CollatzDeltaOne.Single.Prefix
