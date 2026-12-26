import Mathlib

/-!
Finite identities for the two independent starts in the rough fourth moment.
The estimates on the one-start means are separate hypotheses.
-/

noncomputable section

namespace MasterPackage.HardyLittlewood.RoughFourth

open scoped BigOperators

/-- Normalized one-start mass over the integers in `(X, 2X]`. -/
def mean2 (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((Real.log X) ^ 2 / (X : ℝ)) * ∑ n ∈ Finset.Ioc X (2 * X), f n

/-- The quadratic expression in two normalized masses. -/
def energy (a b x y : ℝ) : ℝ :=
  (b * x ^ 2 + a * y ^ 2) / (a + b)

/-- The two starts vary independently, including the diagonal. -/
def doubleEnergy (X : ℕ) (a b : ℝ) (A B : ℕ → ℝ) : ℝ :=
  ((Real.log X) ^ 2 / (X : ℝ)) ^ 2 *
    ∑ n ∈ Finset.Ioc X (2 * X), ∑ m ∈ Finset.Ioc X (2 * X),
      (b * A n * A m + a * B n * B m) / (a + b)

theorem mean2_add (X : ℕ) (A B : ℕ → ℝ) :
    mean2 X (fun n => A n + B n) = mean2 X A + mean2 X B := by
  unfold mean2
  rw [Finset.sum_add_distrib, mul_add]

theorem mean2_sub (X : ℕ) (A B : ℕ → ℝ) :
    mean2 X (fun n => A n - B n) = mean2 X A - mean2 X B := by
  unfold mean2
  rw [Finset.sum_sub_distrib, mul_sub]

theorem mean2_nonneg (X : ℕ) (A : ℕ → ℝ)
    (hA : ∀ n ∈ Finset.Ioc X (2 * X), 0 ≤ A n) :
    0 ≤ mean2 X A := by
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg hA)

/-- Expansion of the second weight in (115). -/
theorem energy_pair_expansion (w₁ w₂ e₁ e₂ : ℝ) :
    (w₁ + e₁) * (w₂ + e₂) - w₁ * w₂ = e₁ * w₂ + w₁ * e₂ + e₁ * e₂ := by
  ring

/-- Factor the independent sums. This uses no cancellation of a denominator. -/
theorem doubleEnergy_eq (X : ℕ) (a b : ℝ) (A B : ℕ → ℝ) :
    doubleEnergy X a b A B = energy a b (mean2 X A) (mean2 X B) := by
  unfold doubleEnergy energy mean2
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem energy_nonneg (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ energy a b x y := by
  exact div_nonneg
    (add_nonneg (mul_nonneg hb (sq_nonneg x)) (mul_nonneg ha (sq_nonneg y)))
    (add_nonneg ha hb)

theorem doubleEnergy_nonneg (X : ℕ) (a b : ℝ) (A B : ℕ → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ doubleEnergy X a b A B := by
  rw [doubleEnergy_eq]
  exact energy_nonneg a b _ _ ha hb

theorem energy_exact (a b d : ℝ) (hab : a + b ≠ 0) :
    energy a b (a + d) (b - d) = a * b + d ^ 2 := by
  unfold energy
  apply (div_eq_iff hab).2
  ring

/-- Equation (105) separates the total mass from the error in its split. -/
theorem energy_split (a b x y : ℝ) (hab : a + b ≠ 0) :
    energy a b x y =
      a * b * ((x + y) / (a + b)) ^ 2 + (x - a * (x + y) / (a + b)) ^ 2 := by
  unfold energy
  field_simp [hab] <;> ring

private theorem square_error_bound (x u M δ : ℝ)
    (hu : |u| ≤ 2 * M) (hδ : δ ≤ 1) (hx : |x - u| ≤ δ) :
    |x ^ 2 - u ^ 2| ≤ δ * (4 * M + 1) := by
  have hx' : |x| ≤ δ + 2 * M := by
    calc
      |x| = |(x - u) + u| := by rw [sub_add_cancel]
      _ ≤ |x - u| + |u| := abs_add_le _ _
      _ ≤ δ + 2 * M := add_le_add hx hu
  have hsum : |x + u| ≤ 4 * M + 1 := by
    calc
      |x + u| ≤ |x| + |u| := abs_add_le _ _
      _ ≤ 4 * M + 1 := by linarith
  rw [show x ^ 2 - u ^ 2 = (x - u) * (x + u) by ring, abs_mul]
  exact mul_le_mul hx hsum (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Uniform error transfer for both the limiting and the finite benchmarks.
The two one-start errors need not have opposite signs. -/
theorem energy_error (a b x y d M δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M)
    (hd : |d| ≤ M) (hδ : δ ≤ 1)
    (hx : |x - (a + d)| ≤ δ) (hy : |y - (b - d)| ≤ δ) :
    |(energy a b x y - a * b) - d ^ 2| ≤ δ * (4 * M + 1) := by
  have hab : 0 < a + b := add_pos ha hb
  have had : |a + d| ≤ 2 * M := by
    calc
      |a + d| ≤ |a| + |d| := abs_add_le _ _
      _ ≤ 2 * M := by rw [abs_of_pos ha]; linarith
  have hbd : |b - d| ≤ 2 * M := by
    rw [sub_eq_add_neg]
    calc
      |b + -d| ≤ |b| + |-d| := abs_add_le _ _
      _ ≤ 2 * M := by rw [abs_of_pos hb, abs_neg]; linarith
  have hxx := square_error_bound x (a + d) M δ had hδ hx
  have hyy := square_error_bound y (b - d) M δ hbd hδ hy
  have he :
      (energy a b x y - a * b) - d ^ 2 =
        (b * (x ^ 2 - (a + d) ^ 2) + a * (y ^ 2 - (b - d) ^ 2)) / (a + b) := by
    unfold energy
    field_simp [hab.ne'] <;> ring
  rw [he, abs_div, abs_of_pos hab]
  apply (div_le_iff₀ hab).2
  calc
    _ ≤ |b * (x ^ 2 - (a + d) ^ 2)| + |a * (y ^ 2 - (b - d) ^ 2)| := abs_add_le _ _
    _ = b * |x ^ 2 - (a + d) ^ 2| + a * |y ^ 2 - (b - d) ^ 2| := by
      rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos ha]
    _ ≤ b * (δ * (4 * M + 1)) + a * (δ * (4 * M + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hxx hb.le) (mul_le_mul_of_nonneg_left hyy ha.le)
    _ = δ * (4 * M + 1) * (a + b) := by ring

theorem doubleEnergy_error (X : ℕ) (A B : ℕ → ℝ) (a b d M δ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M)
    (hd : |d| ≤ M) (hδ : δ ≤ 1)
    (hx : |mean2 X A - (a + d)| ≤ δ) (hy : |mean2 X B - (b - d)| ≤ δ) :
    |(doubleEnergy X a b A B - a * b) - d ^ 2| ≤ δ * (4 * M + 1) := by
  rw [doubleEnergy_eq]
  exact energy_error a b _ _ d M δ ha hb haM hbM hd hδ hx hy

/-- Total of the finite constants in (117). -/
theorem energy_benchmark_total (S w e : ℝ) :
    S * w ^ 2 + S * (2 * w * e + e ^ 2) = S * (w + e) ^ 2 := by
  ring

/-- In (129), `x` is the first mass, `t` the observed total and `s` its benchmark. -/
theorem energy_share_error (x t a s d δ : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hx0 : 0 ≤ x) (hxt : x ≤ t) (hx : |x - (a + d)| ≤ δ) (hts : |t - s| ≤ δ) :
    |(x / t - a / s) - d / s| ≤ 2 * δ / s := by
  have hfrac : |x / t| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hx0 ht.le)]
    exact (div_le_iff₀ ht).2 (by simpa using hxt)
  have hprod : |(x / t) * (s - t)| ≤ δ := by
    rw [abs_mul, abs_sub_comm s t]
    exact (mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)).trans (by simpa using hts)
  have he : (x / t - a / s) - d / s = ((x - (a + d)) + (x / t) * (s - t)) / s := by
    field_simp [hs.ne', ht.ne'] <;> ring
  rw [he, abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  calc
    _ ≤ |x - (a + d)| + |(x / t) * (s - t)| := abs_add_le _ _
    _ ≤ δ + δ := add_le_add hx hprod
    _ = 2 * δ := by ring

end MasterPackage.HardyLittlewood.RoughFourth
