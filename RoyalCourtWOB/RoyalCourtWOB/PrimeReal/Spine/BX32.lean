import RoyalCourtWOB.PrimeReal.Spine.Core

/-! BX32. A quarter-step gap prevents carries in sums of two marker codes. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section

def z (b : ℕ → ℚ) (A : Set ℕ) : ℝ :=
  ∑' n, (digit A n : ℝ) * (b n : ℝ)

structure MarkerGap (b : ℕ → ℚ) : Prop where
  pos : ∀ n, 0 < b n
  step : ∀ n, b (n+1) ≤ b n / 4

@[simp] theorem z_empty (b : ℕ → ℚ) : z b ∅ = 0 := by
  simp [z, digit]

@[simp] theorem z_singleton (b : ℕ → ℚ) (n : ℕ) : z b {n} = (b n : ℝ) := by
  unfold z
  rw [tsum_eq_single n]
  · simp [digit]
  · intro k hk
    simp [digit, hk]

variable {b : ℕ → ℚ}

namespace MarkerGap

theorem pos_real (h : MarkerGap b) (n : ℕ) : 0 < (b n : ℝ) := by
  exact_mod_cast h.pos n

private theorem step_real (h : MarkerGap b) (n : ℕ) :
    (b (n+1) : ℝ) ≤ (b n : ℝ) / 4 := by
  exact_mod_cast h.step n

private theorem geom (h : MarkerGap b) (n k : ℕ) :
    (b (k + n) : ℝ) ≤ (1/4 : ℝ)^k * (b n : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ]
    linarith only [ih, h.step_real (k+n)]

private theorem estimate (h : MarkerGap b) (n : ℕ) :
    Summable (fun k : ℕ => (b (k + n) : ℝ)) ∧
      (∑' k : ℕ, (b (k + n) : ℝ)) ≤ 4 * (b n : ℝ) / 3 := by
  have hg := (hasSum_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).mul_right (b n : ℝ)
  have hs : Summable (fun k : ℕ => (b (k + n) : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => (h.pos_real (k+n)).le) (h.geom n) hg.summable
  refine ⟨hs, le_trans (hs.tsum_le_tsum (h.geom n) hg.summable) ?_⟩
  rw [hg.tsum_eq]
  norm_num <;> linarith

theorem summable (h : MarkerGap b) : Summable (fun n => (b n : ℝ)) :=
  (h.estimate 0).1

theorem suffix_le (h : MarkerGap b) (n : ℕ) :
    (∑' k : ℕ, (b (k + n) : ℝ)) ≤ 4 * (b n : ℝ) / 3 :=
  (h.estimate n).2

theorem tail (h : MarkerGap b) (n : ℕ) :
    (∑' k : ℕ, (b (k + (n+1)) : ℝ)) ≤ (b n : ℝ) / 3 := by
  linarith only [h.suffix_le (n+1), h.step_real n]

private theorem bounds (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    0 ≤ (digit A n : ℝ) * (b n : ℝ) ∧ (digit A n : ℝ) * (b n : ℝ) ≤ (b n : ℝ) := by
  by_cases hn : n ∈ A
  · rw [digit_mem hn, Rat.cast_one, one_mul]
    exact ⟨(h.pos_real n).le, le_rfl⟩
  · rw [digit_notMem hn, Rat.cast_zero, zero_mul]
    exact ⟨le_rfl, (h.pos_real n).le⟩

private theorem summable_shift (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    Summable (fun k : ℕ => (digit A (k+n) : ℝ) * (b (k+n) : ℝ)) :=
  Summable.of_nonneg_of_le (fun k => (h.bounds A (k+n)).1)
    (fun k => (h.bounds A (k+n)).2) (h.estimate n).1

theorem summable_digit (h : MarkerGap b) (A : Set ℕ) :
    Summable (fun n => (digit A n : ℝ) * (b n : ℝ)) :=
  h.summable_shift A 0

theorem range_bounds (h : MarkerGap b) (A : Set ℕ) :
    0 ≤ z b A ∧ z b A ≤ z b Set.univ := by
  refine ⟨tsum_nonneg (fun n => (h.bounds A n).1), ?_⟩
  refine (h.summable_digit A).tsum_le_tsum ?_ (h.summable_digit Set.univ)
  intro n
  simpa [digit] using (h.bounds A n).2

def rest (b : ℕ → ℚ) (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (digit A (k+n) : ℝ) * (b (k+n) : ℝ)

theorem rest_step (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    rest b A n = (digit A n : ℝ) * (b n : ℝ) + rest b A (n+1) := by
  have shift (k : ℕ) : k + 1 + n = k + (n + 1) := by omega
  simpa only [rest, Nat.zero_add, shift] using
    (h.summable_shift A n).tsum_eq_zero_add

theorem rest_bounds (h : MarkerGap b) (A : Set ℕ) (n : ℕ) :
    0 ≤ rest b A (n+1) ∧ rest b A (n+1) ≤ (b n : ℝ) / 3 := by
  refine ⟨tsum_nonneg (fun k => (h.bounds A (k+(n+1))).1), ?_⟩
  exact le_trans ((h.summable_shift A (n+1)).tsum_le_tsum
    (fun k => (h.bounds A (k+(n+1))).2) (h.estimate (n+1)).1) (h.tail n)

private theorem cancel_prefix (h : MarkerGap b) {A B : Set ℕ} (n : ℕ)
    (e : ∀ i < n, i ∈ A ↔ i ∈ B) :
    z b A - z b B = rest b A n - rest b B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : digit A n = digit B n := by
      by_cases ha : n ∈ A
      · rw [digit_mem ha, digit_mem ((e n (Nat.lt_succ_self n)).mp ha)]
      · have hb : n ∉ B := fun hm => ha ((e n (Nat.lt_succ_self n)).mpr hm)
        rw [digit_notMem ha, digit_notMem hb]
    rw [ih (fun i hi => e i (Nat.lt_succ_of_lt hi)), h.rest_step A n,
      h.rest_step B n, hd]
    ring

/-- Agreement through digit n bounds the distance of the values. -/
theorem prefix_bound (h : MarkerGap b) {A B : Set ℕ} (n : ℕ)
    (e : ∀ i ≤ n, i ∈ A ↔ i ∈ B) :
    |z b A - z b B| ≤ (b n : ℝ) / 3 := by
  rw [h.cancel_prefix (A := A) (B := B) (n+1) (fun i hi => e i (Nat.le_of_lt_succ hi))]
  obtain ⟨a₀,a₁⟩ := h.rest_bounds A n
  obtain ⟨b₀,b₁⟩ := h.rest_bounds B n
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The first differing digit determines both sign and separation. -/
theorem first_difference (h : MarkerGap b) {A B : Set ℕ} (n : ℕ)
    (e : ∀ i < n, i ∈ A ↔ i ∈ B) (ha : n ∈ A) (hb : n ∉ B) :
    2 * (b n : ℝ) / 3 ≤ z b A - z b B := by
  rw [h.cancel_prefix n e, h.rest_step A n, h.rest_step B n,
    digit_mem ha, digit_notMem hb]
  have hl := (h.rest_bounds A n).1
  have hu := (h.rest_bounds B n).2
  push_cast
  linarith

/-- In a tail equality the two positive residuals together contribute
at most two thirds of a marker beyond the current position. -/
private theorem peel (h : MarkerGap b) (A B C : Set ℕ) (n : ℕ)
    (he : rest b A n + rest b B n = rest b C n) :
    digit A n + digit B n = digit C n ∧
      rest b A (n+1) + rest b B (n+1) = rest b C (n+1) := by
  rw [h.rest_step A n, h.rest_step B n, h.rest_step C n] at he
  have hd : digit A n + digit B n = digit C n := by
    obtain ⟨a₀,a₁⟩ := h.rest_bounds A n
    obtain ⟨b₀,b₁⟩ := h.rest_bounds B n
    obtain ⟨c₀,c₁⟩ := h.rest_bounds C n
    have hp := h.pos_real n
    by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> by_cases hc : n ∈ C <;>
      norm_num [digit, ha, hb, hc] at he ⊢ <;> linarith
  refine ⟨hd, ?_⟩
  have hr : (digit A n : ℝ) + (digit B n : ℝ) = (digit C n : ℝ) := by
    exact_mod_cast hd
  rw [← hr, add_mul] at he
  linarith

theorem binary (h : MarkerGap b) : BinaryCode (z b) := by
  intro A B C
  constructor
  · intro he
    have hs : ∀ n, rest b A n + rest b B n = rest b C n := by
      intro n
      induction n with
      | zero => exact he
      | succ n ih => exact (h.peel A B C n ih).2
    have hd := fun n => (h.peel A B C n (hs n)).1
    constructor
    · rw [Set.disjoint_left]
      intro n ha hb
      have hn := hd n
      by_cases hc : n ∈ C <;> norm_num [digit, ha, hb, hc] at hn
    · ext n
      change (n ∈ A ∨ n ∈ B) ↔ n ∈ C
      have hn := hd n
      by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> by_cases hc : n ∈ C <;>
        norm_num [digit, ha, hb, hc] at hn <;> simp [ha, hb, hc]
  · rintro ⟨hd, rfl⟩
    unfold z
    rw [← (h.summable_digit A).tsum_add (h.summable_digit B)]
    apply tsum_congr
    intro n
    by_cases ha : n ∈ A
    · have hb := Set.disjoint_left.mp hd ha
      simp [digit, ha, hb]
    · by_cases hb : n ∈ B <;> simp [digit, ha, hb]

end MarkerGap

theorem BX32 (h : MarkerGap b) : Function.Injective (z b) ∧ BinaryCode (z b) := by
  refine ⟨?_, h.binary⟩
  intro A B he
  have ha := (h.binary A ∅ B).mp (by rw [z_empty, add_zero, he])
  simpa using ha.2

end
end RoyalCourtWOB.PrimeReal
