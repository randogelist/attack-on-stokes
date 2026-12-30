import CollatzDeltaOne.Positive.Trimmed.main

/-!
Limit lemmas for Local_bin/CollatzDeltaOne at 2c3f98d389c222d83b460e896d1293f039b49034.
Only the passage from a finite inequality to the limiting lower bound is here.
The finite inequalities are hypotheses. See Density-bound.md sections 1 and 7.
-/
noncomputable section
namespace CollatzDeltaOne.IntervalLimit
open Filter Topology
set_option autoImplicit false

/-- At scale k*n this is the number of successful odd starts through 2*k*n,
divided by n. Indeed successful even starts are twice successful starts. -/
def oddShare (k n : ℕ) : ℝ :=
  (2 * (k : ℝ)) * share ((2*k)*n) - (k : ℝ) * share (k*n)

private theorem scaled {δ : ℝ} (h : Tendsto share atTop (𝓝 δ))
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => share (k*n)) atTop (𝓝 δ) := by
  have ht : Tendsto (fun n : ℕ => k*n) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n hk)
  exact h.comp ht

theorem odd_limit {δ : ℝ} (h : Tendsto share atTop (𝓝 δ))
    (k : ℕ) (hk : 0 < k) :
    Tendsto (oddShare k) atTop (𝓝 ((k:ℝ)*δ)) := by
  have ht := ((scaled h (2*k) (by omega)).const_mul (2*(k:ℝ))).sub
    ((scaled h k hk).const_mul (k:ℝ))
  rw [show 2*(k:ℝ)*δ - (k:ℝ)*δ = (k:ℝ)*δ by ring] at ht
  exact ht

/-- The immediate application uses D = 2^54604.
The needed counting input comes from the odd interval (2n,6n). -/
theorem direct {D δ : ℝ} (hd : 0 < D) (h : Tendsto share atTop (𝓝 δ))
    (count : ∀ᶠ n : ℕ in atTop, 6 ≤ D * (oddShare 3 n - oddShare 1 n)) :
    3 / D ≤ δ := by
  have ht := ((odd_limit h 3 (by decide)).sub (odd_limit h 1 (by decide))).const_mul D
  have hx : (6:ℝ) ≤ D * (((3:ℕ):ℝ)*δ - ((1:ℕ):ℝ)*δ) :=
    ge_of_tendsto ht count
  push_cast at hx
  apply (div_le_iff₀ hd).mpr
  nlinarith only [hx]

def bands (n : ℕ) : ℝ :=
  5 * oddShare 12 n + 7 * oddShare 18 n - 12 * oddShare 7 n

theorem bands_limit {δ : ℝ} (h : Tendsto share atTop (𝓝 δ)) :
    Tendsto bands atTop (𝓝 (102 * δ)) := by
  have ht := (((odd_limit h 12 (by decide)).const_mul 5).add
    ((odd_limit h 18 (by decide)).const_mul 7)).sub
    ((odd_limit h 7 (by decide)).const_mul 12)
  have he : 5 * (((12:ℕ):ℝ)*δ) + 7 * (((18:ℕ):ℝ)*δ) -
      12 * (((7:ℕ):ℝ)*δ) = 102 * δ := by push_cast; ring
  rw [he] at ht
  exact ht

theorem from_bands {D δ : ℝ} (hd : 0 < D) (h : Tendsto share atTop (𝓝 δ))
    (count : ∀ᶠ n : ℕ in atTop, 108 ≤ D * bands n) :
    1 / D < δ := by
  have hx : (108:ℝ) ≤ D * (102 * δ) :=
    ge_of_tendsto ((bands_limit h).const_mul D) count
  apply (div_lt_iff₀ hd).mpr
  nlinarith only [hx]

/-- Open finite input. Supplying this would prove the rounded power-of-two result. -/
def TwoBandEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, 108 ≤ (2:ℝ)^(54585:ℕ) * bands n

theorem improved_of_two_band_estimate (count : TwoBandEstimate) :
    ∃ δ : ℝ, 1 / (2:ℝ)^(54585:ℕ) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,ht⟩ := CollatzDeltaOne.Positive.Trimmed.main
  have h : Tendsto share atTop (𝓝 δ) := ht
  exact ⟨δ, from_bands (by positivity) h count, hu, h⟩

#print axioms direct
#print axioms improved_of_two_band_estimate

end CollatzDeltaOne.IntervalLimit
end
