import Mathlib

/-!
Numerical part of the source-mass estimate.
Each decimal in this file denotes an exact rational number.
The hypothesis on x is the opening bound before the five passes.
-/
noncomputable section
namespace CollatzDeltaOne.Ridge
set_option autoImplicit false
set_option exponentiation.threshold 1100
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def five (x : ℝ) : ℝ :=
  let a := 1.350728 * x^2
  let b := 1.557629 * a^2
  let c := 1.998978 * b^2
  let d := 2.713993 * c^2
  3.625490 * d^2

def earnings (x : ℝ) : ℝ :=
  (0.000342 - (0.190476:ℝ) * (2/3) * 2^753 * five x) * 2^16 / 1.04

private def entry : ℝ := 0.727868 / 2^24

/-- Carry a rounded lower bound on the rescaled power to the next block. -/
private theorem lift16 {t a b : ℝ} {n e : ℕ} (d : ℕ)
    (ha : 0 ≤ a) (h : a ≤ t^n * 2^e) (hb : b ≤ a^16 * 2^d) :
    b ≤ t^(n*16) * 2^(e*16+d) := by
  calc
    b ≤ a^16 * 2^d := hb
    _ ≤ (t^n * 2^e)^16 * 2^d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 16) (by positivity)
    _ = _ := by rw [mul_pow, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]

/-- The successive exponents are 24, 391, 6261, 100181 and 1602896. -/
private theorem entry_bound : 1 ≤ entry^65536 * 2^1602896 := by
  have h₀ : 0.727868 ≤ entry^1 * 2^24 := by norm_num [entry]
  have h₁ : 0.79442333 ≤ entry^16 * 2^391 :=
    lift16 (t := entry) (n := 1) (e := 24) (b := 0.79442333) 7 (by norm_num) h₀ (by norm_num)
  have h₂ : 0.80534471 ≤ entry^256 * 2^6261 :=
    lift16 (t := entry) (n := 16) (e := 391) (b := 0.80534471) 5 (by norm_num) h₁ (by norm_num)
  have h₃ : 1 ≤ entry^4096 * 2^100181 :=
    lift16 (t := entry) (n := 256) (e := 6261) (b := 1) 5 (by norm_num) h₂ (by norm_num)
  exact lift16 (t := entry) (n := 4096) (e := 100181) (b := 1) 0 (by norm_num) h₃ (by norm_num)

theorem opening {x : ℝ} (hx : 0 ≤ x) (h : x^65536 * 2^1602896 ≤ 1) :
    x ≤ 0.727868 / 2^24 := by
  have he : 0 ≤ entry := by norm_num [entry]
  have hp : x^65536 ≤ entry^65536 :=
    le_of_mul_le_mul_right (h.trans entry_bound)
      (pow_pos (by norm_num : (0:ℝ) < 2) 1602896)
  exact (pow_le_pow_iff_left₀ hx he (by decide : (65536:ℕ) ≠ 0)).mp hp

private theorem pass_step {x y : ℝ} (q : ℝ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (h : x ≤ y) : 0 ≤ q*x^2 ∧ q*x^2 ≤ q*y^2 :=
  ⟨mul_nonneg hq (sq_nonneg _), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) hq⟩

private theorem five_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : five x ≤ five y := by
  have h₁ := pass_step 1.350728 (by norm_num) hx h
  have h₂ := pass_step 1.557629 (by norm_num) h₁.1 h₁.2
  have h₃ := pass_step 1.998978 (by norm_num) h₂.1 h₂.2
  have h₄ := pass_step 2.713993 (by norm_num) h₃.1 h₃.2
  exact (pass_step 3.625490 (by norm_num) h₄.1 h₄.2).2

theorem source_mass {x : ℝ} (hx : 0 ≤ x) (h : x^65536 * 2^1602896 ≤ 1) :
    4.48868 ≤ earnings x := by
  have hbase : 4.48868 ≤ earnings entry := by norm_num [earnings, five, entry]
  have hf : five x ≤ five entry := five_mono hx (opening hx h)
  refine hbase.trans ?_
  unfold earnings
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hf (by norm_num)) _

theorem price {x : ℝ} (hx : 0 ≤ x) (h : x^65536 * 2^1602896 ≤ 1) :
    55/8 ≤ earnings x * ((3:ℝ)^531/2^841) := by
  calc
    (55:ℝ)/8 ≤ 4.48868 * ((3:ℝ)^531/2^841) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (source_mass hx h) (by positivity)

#print axioms opening
#print axioms source_mass
#print axioms price

end CollatzDeltaOne.Ridge
end
