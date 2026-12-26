import RHRedPrimeRoot.RRProfile.Joint.Spine.Center
import RHRedPrimeRoot.RRProfile.BX24.main

/-! R05 (37), fixed-height predicate of (39), and a fixed-height version
of (43). The coefficients here are spectral sums. Certification of a
particular analytic cutoff is a separate task. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.Joint

open RHRedPrimeRoot.RRProfile.BX22
open RHRedPrimeRoot.RRProfile.BX23
open RHRedPrimeRoot.RRProfile.BX24

/-- Rounding with the smaller of the two integers chosen in a tie. -/
def digit (n : ℕ) (x : ℝ) : ℤ := ⌈(2:ℝ)^n * x - 1 / 2⌉

theorem digit_certified (n : ℕ) (x : ℝ) : Certified n x (digit n x) := by
  refine ⟨x, x, ?_, ?_, ?_⟩
  · rw [sub_self, abs_zero]
    unfold tailBudget
    positivity
  · norm_num
  · unfold digit
    have hl := Int.le_ceil ((2:ℝ)^n * x - 1 / 2)
    have hu := Int.ceil_lt_add_one ((2:ℝ)^n * x - 1 / 2)
    rw [abs_le]
    constructor <;> linarith

namespace Spectrum

variable {ι : Type*} (s : Spectrum ι)

theorem line_of_bounded {p : ℕ} (hp : 1 < p) {C : ℝ} (hc : 0 ≤ C)
    (N : ℕ) (hb : ∀ n : ℕ, N ≤ n → ‖readout p n s.a s.w‖ ≤ C) : s.OnLine := by
  apply s.line_of_raw
  refine ⟨2 * C, by positivity, N, ?_⟩
  intro n hn
  rw [s.raw_eq_twice hp, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (hb n hn) (by norm_num)

theorem fixed_height {p : ℕ} (hp : 1 < p) :
    (s.OnLine ↔ ∀ n : ℕ, 1 ≤ n → ‖readout p n s.a s.w‖ ≤ s.mass) ∧
    (s.OnLine ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖readout p n s.a s.w‖ ≤ s.mass) :=
  ⟨⟨fun h n _ => s.line_bound hp h n, s.line_of_bounded hp s.mass_nonneg 1⟩,
   ⟨fun h => ⟨0, fun n _ => s.line_bound hp h n⟩,
    fun ⟨N, hN⟩ => s.line_of_bounded hp s.mass_nonneg N hN⟩⟩

/-- No off-line block-growth hypothesis is required. Eventual boundedness
of the rounded data suffices because the height is fixed. -/
theorem guard_iff {p : ℕ} (hp : 1 < p) (h k : ℕ → ℤ)
    (hh : ∀ n : ℕ, 1 ≤ n → Certified n ‖readout p n s.a s.w‖ (h n))
    (hk : ∀ n : ℕ, 1 ≤ n → Certified n s.mass (k n)) :
    (s.OnLine ↔ ∀ n : ℕ, 1 ≤ n → excess (h n) (k n) = 0) ∧
    (s.OnLine ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → excess (h n) (k n) = 0) := by
  have forward : s.OnLine → ∀ n : ℕ, 1 ≤ n → excess (h n) (k n) = 0 := by
    intro hon n hn
    apply (excess_zero_iff _ _).mpr
    apply guard_of_bound _ _ _ _ (hh n hn).scaled_error (hk n hn).scaled_error
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^n), abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (s.line_bound hp hon n) (by positivity)
  have reverse : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → excess (h n) (k n) = 0) → s.OnLine := by
    rintro ⟨N, hN⟩
    refine s.line_of_bounded hp (C := s.mass + 4)
      (add_nonneg s.mass_nonneg (by norm_num)) (max N 1) ?_
    intro n hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hg := (excess_zero_iff _ _).mp (hN n ((le_max_left _ _).trans hn))
    have hb := guard_implies_bound _ _ _ _ (hh n hn1).scaled_error (hk n hn1).scaled_error hg
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^n), abs_of_nonneg (norm_nonneg _)] at hb
    have hd : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
    linarith only [hb, hd]
  exact ⟨⟨forward, fun h₀ => reverse ⟨1, h₀⟩⟩, ⟨fun hp' => ⟨1, forward hp'⟩, reverse⟩⟩

/-- Exact real rounding is a mathematical specialization. It does not
supply an algorithm for evaluating an infinite spectral sum. -/
theorem main {p : ℕ} (hp : 1 < p) :
    s.OnLine ↔ ∀ n : ℕ, 1 ≤ n →
      excess (digit n ‖readout p n s.a s.w‖) (digit n s.mass) = 0 :=
  (s.guard_iff hp (fun n => digit n ‖readout p n s.a s.w‖) (fun n => digit n s.mass)
    (fun n _ => digit_certified n _) (fun n _ => digit_certified n _)).1

#print axioms positive_envelope_iff
#print axioms raw_eq_twice
#print axioms fixed_height
#print axioms guard_iff
#print axioms main

end Spectrum
end RHRedPrimeRoot.RRProfile.Joint
end
