-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Envelope

/-! The complete ordinary path to a low value with a finite bound on the exceptions. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open scoped Classical
variable {x i t j k N : ℕ}

noncomputable def radiusAt (k x : ℕ) : ℝ :=
  64 * (Real.log x / Nat.sqrt k) + 2 ^ 23 * (k : ℝ) ^ 2

def Follows (x t : ℕ) (R : ℝ) : Prop :=
  ∀ i ≤ t, 0 < collatz^[i] x ∧ |Real.log (collatz^[i] x) + speed * i - Real.log x| ≤ R

def Lands (x B : ℕ) (R : ℝ) : Prop :=
  ∃ t, collatz^[t] x < B ∧ |speed * t - Real.log x| ≤ R ∧ Follows x t R

private theorem regular_step (hx : 0 < x) :
    0 < collatz x ∧ |Real.log (collatz x) + speed - Real.log x| ≤ 3 := by
  have h : x ≤ 2 * collatz x ∧ collatz x ≤ 4 * x := by unfold collatz; split <;> omega
  have hp : 0 < collatz x := by omega
  have lo := Real.log_le_log (by positivity : (0 : ℝ) < x)
    (show (x : ℝ) ≤ 2 * collatz x by exact_mod_cast h.1)
  have hi := Real.log_le_log (by positivity : (0 : ℝ) < collatz x)
    (show (collatz x : ℝ) ≤ 4 * x by exact_mod_cast h.2)
  rw [Real.log_mul (by positivity) (by positivity)] at lo hi
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hi
  push_cast at hi
  exact ⟨hp, abs_le.mpr (by constructor <;>
    linarith only [hi, lo, Real.log_two_lt_d9, speed_bounds.1, speed_bounds.2])⟩

private theorem follows_time (hx : 0 < x) (hi : i ≤ clock x t)
    (h : ∀ a ≤ t, Accurate x a (tolerance k x)) :
    0 < collatz^[i] x ∧ |Real.log (collatz^[i] x) + speed * i - Real.log x| ≤
        2 * tolerance k x + 3 := by
  obtain ⟨s, hs, e⟩ := covers_time hi
  have hc := clock_error (h s hs)
  have hp := positive hx s
  rcases e with rfl|rfl
  · rw [ordinary]
    exact ⟨hp, hc.trans (by linarith)⟩
  · rw [Function.iterate_succ_apply', ordinary, Nat.cast_succ]
    obtain ⟨h1, h2⟩ := regular_step hp
    rw [abs_le] at hc h2
    refine ⟨h1, abs_le.mpr ?_⟩
    constructor <;> linarith only [hc, h2]

theorem lands (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k) (hx : 0 < x)
    (hf : ¬Stranded (2 ^ (312 * j)) k x) :
    Lands x (2 ^ (312 * j)) (radiusAt k x) := by
  have hj : 1 ≤ j := by
    by_contra! hj
    rw [show j = 0 by omega, pow_zero] at hk
    omega
  obtain ⟨t, hu, he⟩ := first_path hj big hx hf
  have hp := positive hx t
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (show 0 < k ^ 2 from pow_pos (by omega) _)
  have ht : 312 * j ≤ k ^ 2 := by
    have h : j < k := by rw [hk]; exact Nat.lt_two_pow_self
    rw [sq]
    exact Nat.mul_le_mul (by omega) h.le
  have h2 : Real.log (advance x t) ≤ (k : ℝ) ^ 2 := by
    have hh := hu.le.trans (Nat.pow_le_pow_right (by decide) ht)
    have hv := Real.log_le_log (show (0 : ℝ) < advance x t by positivity)
      (show (advance x t : ℝ) ≤ 2 ^ (k ^ 2) by exact_mod_cast hh)
    rw [Real.log_pow, Nat.cast_pow] at hv
    exact hv.trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [Real.log_two_lt_d9]))
  refine ⟨clock x t, by rwa [ordinary], ?_, ?_⟩
  · have h3 := Real.log_natCast_nonneg (advance x t)
    have h4 := abs_le.mp (clock_error (he t le_rfl))
    unfold radiusAt
    unfold tolerance at h4
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4]
  · intro i hi
    obtain ⟨hp', hh⟩ := follows_time hx hi he
    refine ⟨hp', hh.trans ?_⟩
    unfold tolerance radiusAt
    linarith only [h1]

/-- At every N, failing either the low visit or the full path estimate is rare. -/
theorem controlled_finite (j N : ℕ) :
    2 ^ j * #{x ∈ range N | 0 < x ∧ ¬ Lands x (2 ^ (312 * j)) (radiusAt (2 ^ j) x)} ≤
      2 ^ 40 * N := by
  by_cases high : 2 ^ 40 ≤ 2 ^ j
  · refine exceptional (j := j) rfl ?_
    intro x hx
    obtain ⟨hx, hp, hn⟩ := mem_filter.mp hx
    exact ⟨mem_range.mp hx, of_not_not (fun h => hn (lands rfl high hp h))⟩
  · exact Nat.mul_le_mul (le_of_not_ge high)
      ((card_le_card (filter_subset _ (range N))).trans_eq (card_range N))

end CollatzLocal.Power
end
