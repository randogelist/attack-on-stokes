import Mathlib

/-!
R05 T3. The analytic tail estimate and the off-line growth estimate
are hypotheses at the boundary of this file. The dyadic budget, integer
slack, two-sided score comparison and the eventual test are proved here.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX24

def guardPass (h k : ℤ) : Prop := |h| ≤ k + 2

def excess (h k : ℤ) : ℤ := max 0 (|h| - k - 2)

noncomputable def score (n : ℕ) (h k : ℤ) : ℝ :=
  (excess h k : ℝ) / ((2 : ℝ) ^ n + |(k : ℝ)|)

theorem excess_zero_iff (h k : ℤ) : excess h k = 0 ↔ guardPass h k := by
  unfold excess guardPass
  constructor
  · intro he
    have hu := le_max_right (0 : ℤ) (|h| - k - 2)
    rw [he] at hu
    linarith
  · intro hg
    exact max_eq_left (by linarith)

theorem guard_of_bound (h k : ℤ) (H M : ℝ)
    (hh : |(h : ℝ) - H| ≤ 1) (hk : |(k : ℝ) - M| ≤ 1)
    (hline : |H| ≤ M) : guardPass h k := by
  have hp := abs_le.mp hh
  have hq := abs_le.mp hk
  have hr := abs_le.mp hline
  have g : |(h : ℝ)| ≤ (k : ℝ) + 2 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hr.1, hr.2]
  unfold guardPass
  exact_mod_cast g

theorem guard_implies_bound (h k : ℤ) (H M : ℝ)
    (hh : |(h : ℝ) - H| ≤ 1) (hk : |(k : ℝ) - M| ≤ 1)
    (hg : guardPass h k) : |H| ≤ M + 4 := by
  unfold guardPass at hg
  have g : |(h : ℝ)| ≤ (k : ℝ) + 2 := by exact_mod_cast hg
  have hp := abs_le.mp hh
  have hq := abs_le.mp hk
  have hr := abs_le.mp g
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, hq.2, hr.1, hr.2]

/-- Numerical majorant after the Euler tail and Cauchy estimate in (42). -/
noncomputable def tailBudget (n : ℕ) : ℝ :=
  100 * ((n : ℝ) + 2) * (81 / 512 : ℝ) ^ n / 2 ^ 18

theorem scaled_tail_budget (n : ℕ) : (2 : ℝ) ^ n * tailBudget n ≤ 1 / 64 := by
  induction n with
  | zero => norm_num [tailBudget]
  | succ n ih =>
    apply le_trans _ ih
    have hp : (0 : ℝ) ≤ 2 ^ n * (81 / 512 : ℝ) ^ n := by positivity
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp
    simp only [tailBudget, Nat.cast_succ, pow_succ]
    linarith only [hp, hn]

/-- The three independent error sources are cutoff, dyadic approximation
and rounding. Either nearest-integer tie convention satisfies the last bound. -/
def Certified (n : ℕ) (target : ℝ) (z : ℤ) : Prop :=
  ∃ x d : ℝ, |x - target| ≤ tailBudget n ∧
    (2 : ℝ) ^ n * |d - x| ≤ 1 / 8 ∧
    |(z : ℝ) - 2 ^ n * d| ≤ 1 / 2

theorem Certified.scaled_error {n : ℕ} {a : ℝ} {z : ℤ} (hc : Certified n a z) :
    |(z : ℝ) - 2 ^ n * a| ≤ 1 := by
  obtain ⟨x, d, hx, hd, hz⟩ := hc
  have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
  have h₁ := (mul_le_mul_of_nonneg_left hx hp).trans (scaled_tail_budget n)
  have h₂ : |(2 : ℝ) ^ n * (d - x)| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hp]
    exact hd
  have h₃ : |(2 : ℝ) ^ n * (x - a)| ≤ 1 / 64 := by
    rw [abs_mul, abs_of_nonneg hp]
    exact h₁
  rw [abs_le] at hz h₂ h₃ ⊢
  constructor <;> linarith [hz.1, hz.2, h₂.1, h₂.2, h₃.1, h₃.2]

private theorem ratio_transfer {U E D A : ℝ}
    (hD : 0 < D) (hA : 0 < A) (he : 0 ≤ E) (heu : E ≤ U)
    (hue : U ≤ E + 4 * A) (had : A ≤ 2 * D) (hda : D ≤ 2 * A) :
    E / D ≤ 2 * (U / A) ∧ U / A ≤ 2 * (E / D) + 4 := by
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right heu hA.le,
      mul_le_mul_of_nonneg_left had (he.trans heu)]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hue hD.le,
      mul_le_mul_of_nonneg_left hda he]

/-- Uniform two-sided comparison between the computable score and the
normalized real coefficient. No zero hypothesis is needed here. -/
theorem score_sandwich {n : ℕ} {H M : ℝ} {h k : ℤ}
    (hh : Certified n H h) (hk : Certified n M k) (hm : 0 ≤ M) :
    score n h k ≤ 2 * (|H| / (1 + M)) ∧
    |H| / (1 + M) ≤ 2 * score n h k + 4 := by
  let d := (2 : ℝ) ^ n
  have hd : 0 < d := by unfold d; positivity
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp := abs_le.mp hh.scaled_error
  have hq := abs_le.mp hk.scaled_error
  change -(1 : ℝ) ≤ (h : ℝ) - d * H ∧ (h : ℝ) - d * H ≤ 1 at hp
  change -(1 : ℝ) ≤ (k : ℝ) - d * M ∧ (k : ℝ) - d * M ≤ 1 at hq
  have hdm := mul_nonneg hd.le hm
  have plus : |(h : ℝ)| ≤ d * |H| + 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, mul_le_mul_of_nonneg_left (le_abs_self H) hd.le,
      mul_le_mul_of_nonneg_left (neg_le_abs H) hd.le]
  have minus : d * |H| ≤ |(h : ℝ)| + 1 := by
    rw [← abs_of_pos hd, ← abs_mul, abs_le]
    constructor <;> linarith [hp.1, hp.2, le_abs_self (h : ℝ), neg_le_abs (h : ℝ)]
  have km : |(k : ℝ)| ≤ d * M + 1 := by
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2]
  have ec : (excess h k : ℝ) = max 0 (|(h : ℝ)| - (k : ℝ) - 2) := by
    unfold excess
    rcases le_total (|h| - k - 2) 0 with he | he
    · have he' : |(h : ℝ)| - (k : ℝ) - 2 ≤ 0 := by exact_mod_cast he
      rw [max_eq_left he, max_eq_left he']
      norm_num
    · have he' : 0 ≤ |(h : ℝ)| - (k : ℝ) - 2 := by exact_mod_cast he
      rw [max_eq_right he, max_eq_right he']
      norm_cast
  have hE : 0 ≤ (excess h k : ℝ) := by
    rw [ec]
    exact le_max_left _ _
  have hU : (excess h k : ℝ) ≤ d * |H| := by
    rw [ec]
    exact max_le (mul_nonneg hd.le (abs_nonneg H)) (by linarith [hq.1])
  have hL : d * |H| ≤ (excess h k : ℝ) + 4 * (d * (1 + M)) := by
    rw [ec]
    linarith [hq.2, le_max_right (0 : ℝ) (|(h : ℝ)| - (k : ℝ) - 2)]
  have h₁ : d * (1 + M) ≤ 2 * (d + |(k : ℝ)|) := by
    linarith [hq.1, le_abs_self (k : ℝ), abs_nonneg (k : ℝ)]
  have h₂ : d + |(k : ℝ)| ≤ 2 * (d * (1 + M)) := by linarith
  have h₃ : 0 < d + |(k : ℝ)| := add_pos_of_pos_of_nonneg hd (abs_nonneg _)
  have h₄ : 0 < d * (1 + M) := mul_pos hd (by linarith)
  have ht := ratio_transfer h₃ h₄ hE hU hL h₁ h₂
  rw [mul_div_mul_left _ _ hd.ne'] at ht
  exact ht

/-- A fixed-pair block with rate above one forces an actual positive
integer excess arbitrarily far along the enumerated family. -/
theorem unbounded_blocks {B : ℕ → ℝ} {c R : ℝ} (hc : 0 < c) (hR : 1 < R)
    (blocks : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * R ^ N ≤ B n) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 4 < B n := by
  intro N
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 / c) hR
  obtain ⟨n, hn, hb⟩ := blocks (max N k)
  refine ⟨n, (le_max_left _ _).trans hn, lt_of_lt_of_le ?_ hb⟩
  have hpow := pow_le_pow_right₀ hR.le (le_max_right N k)
  have hlt := (div_lt_iff₀ hc).mp (hk.trans_le hpow)
  rwa [mul_comm] at hlt

end RHRedPrimeRoot.RRProfile.BX24
