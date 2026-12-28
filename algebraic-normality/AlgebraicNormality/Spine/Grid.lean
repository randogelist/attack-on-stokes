import AlgebraicNormality.Spine.Core

/-!
# A finite threshold grid for squared Fourier coefficients

The array is fixed throughout each grid. The arguments use only its entries
and apply to the coefficients of any candidate correction in BX42.
-/

noncomputable section

open Filter Finset Topology

namespace AlgebraicNormality.Analytic

/-- The threshold at index `j` is `1 / 2 ^ j`. -/
def gridThreshold (j : ℕ) : ℝ := ((1 : ℝ) / 2) ^ j

/-- The number of entries whose norm reaches the given threshold. -/
def coefficientCount {H : ℕ} (a : Fin H → ℂ) (η : ℝ) : ℕ :=
  (Finset.univ.filter fun h => η ≤ ‖a h‖).card

/-- The unnormalized sum of squared norms. -/
def coefficientEnergy {H : ℕ} (a : Fin H → ℂ) : ℝ :=
  ∑ h, ‖a h‖ ^ 2

theorem gridThreshold_eq (j : ℕ) : gridThreshold j = 1 / (2 : ℝ) ^ j := by
  simp [gridThreshold, div_pow]

theorem gridThreshold_pos (j : ℕ) : 0 < gridThreshold j := by
  unfold gridThreshold
  positivity

private def gridWeight (η x : ℝ) : ℝ := if η ≤ x then η ^ 2 else 0

private lemma gridWeight_nonneg (η x : ℝ) : 0 ≤ gridWeight η x := by
  unfold gridWeight
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma sum_gridWeight {H : ℕ} (a : Fin H → ℂ) (η : ℝ) :
    (∑ h, gridWeight η ‖a h‖) = η ^ 2 * (coefficientCount a η : ℝ) := by
  unfold gridWeight coefficientCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Markov's inequality at any nonnegative threshold. -/
theorem coefficient_count_markov {H : ℕ} (a : Fin H → ℂ) {η : ℝ} (hη : 0 ≤ η) :
    η ^ 2 * (coefficientCount a η : ℝ) ≤ coefficientEnergy a := by
  rw [← sum_gridWeight]
  unfold coefficientEnergy
  refine Finset.sum_le_sum fun h _ => ?_
  unfold gridWeight
  by_cases hh : η ≤ ‖a h‖
  · rw [if_pos hh]
    exact pow_le_pow_left₀ hη hh 2
  · rw [if_neg hh]
    exact sq_nonneg _

private lemma gridThreshold_step (n : ℕ) :
    gridThreshold n ^ 2 = 4 * gridThreshold (n + 1) ^ 2 := by
  unfold gridThreshold
  rw [pow_succ ((1 : ℝ) / 2) n]
  ring

private lemma grid_point_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    x ^ 2 ≤ gridThreshold n ^ 2 +
      4 * ∑ j ∈ Finset.range (n + 1), gridWeight (gridThreshold j) x := by
  induction n with
  | zero =>
    have hzero : gridThreshold 0 = 1 := by simp [gridThreshold]
    rw [Finset.sum_range_one, hzero]
    unfold gridWeight
    by_cases h : 1 ≤ x
    · rw [if_pos h]
      nlinarith only [pow_le_pow_left₀ hx hx' 2]
    · rw [if_neg h]
      nlinarith only [pow_le_pow_left₀ hx (lt_of_not_ge h).le 2]
  | succ n ih =>
    by_cases h : gridThreshold (n + 1) ≤ x
    · have hterm : gridWeight (gridThreshold (n + 1)) x =
          gridThreshold (n + 1) ^ 2 := by rw [gridWeight, if_pos h]
      rw [Finset.sum_range_succ, hterm]
      nlinarith only [ih, gridThreshold_step n, sq_nonneg (gridThreshold (n + 1))]
    · refine (pow_le_pow_left₀ hx (lt_of_not_ge h).le 2).trans ?_
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => gridWeight_nonneg _ _))

/-- A bound on the same array at all thresholds gives an energy bound.
The first term accounts for entries below the last threshold. -/
theorem coefficient_energy_of_grid {H n : ℕ} (a : Fin H → ℂ) {M : ℝ}
    (ha : ∀ h, ‖a h‖ ≤ 2)
    (hgrid : ∀ j ≤ n, gridThreshold j ^ 2 *
      (coefficientCount a (gridThreshold j) : ℝ) ≤ M) :
    coefficientEnergy a ≤ (H : ℝ) * gridThreshold n ^ 2 +
      4 * ((n : ℝ) + 1) * M := by
  have hsum : (∑ j ∈ Finset.range (n + 1), gridThreshold j ^ 2 *
      (coefficientCount a (gridThreshold j) : ℝ)) ≤
      ∑ _j ∈ Finset.range (n + 1), M :=
    Finset.sum_le_sum fun j hj => hgrid j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  calc
    coefficientEnergy a ≤ ∑ h, (gridThreshold n ^ 2 +
        4 * ∑ j ∈ Finset.range (n + 1), gridWeight (gridThreshold j) ‖a h‖) := by
      unfold coefficientEnergy
      exact Finset.sum_le_sum fun h _ => grid_point_bound n (norm_nonneg _) (ha h)
    _ = (H : ℝ) * gridThreshold n ^ 2 +
        4 * ∑ j ∈ Finset.range (n + 1), gridThreshold j ^ 2 *
          (coefficientCount a (gridThreshold j) : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, Finset.sum_comm]
      simp_rw [sum_gridWeight a]
    _ ≤ (H : ℝ) * gridThreshold n ^ 2 +
        4 * ∑ _j ∈ Finset.range (n + 1), M :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring

private lemma grid_base_bound (b : ℕ) : b + 1 ≤ 2 ^ b := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [pow_succ]
    omega

/-- The linear grid ending at `b * k` suffices for `b ^ k` entries. -/
theorem grid_last_bound (b k : ℕ) :
    ((b ^ k : ℕ) : ℝ) * gridThreshold (b * k) ^ 2 ≤ 1 := by
  have hb : (b : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast (Nat.le_succ b).trans (grid_base_bound b)
  have hH : ((b ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (b * k) := by
    rw [Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hb k
  have htwo : 1 ≤ (2 : ℝ) ^ (b * k) := one_le_pow₀ (by norm_num)
  rw [gridThreshold_eq, div_pow, one_pow, ← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul, pow_two]
  exact hH.trans (le_mul_of_one_le_right (by positivity) htwo)

/-- The grid loses just one power of the scale with an explicit constant. -/
theorem coefficient_energy_grid_polynomial {b k F : ℕ} (a : Fin (b ^ k) → ℂ)
    (hk : 1 ≤ k) (ha : ∀ h, ‖a h‖ ≤ 2)
    (hgrid : ∀ j ≤ b * k, gridThreshold j ^ 2 *
      (coefficientCount a (gridThreshold j) : ℝ) ≤ (k : ℝ) ^ F) :
    coefficientEnergy a ≤ (4 * (b : ℝ) + 5) * (k : ℝ) ^ (F + 1) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hF : (1 : ℝ) ≤ (k : ℝ) ^ F := one_le_pow₀ hk'
  calc
    coefficientEnergy a ≤ ((b ^ k : ℕ) : ℝ) * gridThreshold (b * k) ^ 2 +
        4 * (((b * k : ℕ) : ℝ) + 1) * (k : ℝ) ^ F :=
      coefficient_energy_of_grid a ha hgrid
    _ ≤ 1 + 4 * (((b * k : ℕ) : ℝ) + 1) * (k : ℝ) ^ F :=
      add_le_add (grid_last_bound b k) le_rfl
    _ ≤ _ := by
      rw [Nat.cast_mul, pow_succ]
      nlinarith only [hF, mul_le_mul_of_nonneg_right hk' (pow_nonneg (Nat.cast_nonneg k) F)]

/-- Eventual polynomial energy and a single uniform polynomial count bound
are equivalent for an eventually bounded sequence of arrays. -/
theorem coefficient_energy_iff_grid (b : ℕ) (a : ∀ k : ℕ, Fin (b ^ k) → ℂ)
    (ha : ∀ᶠ k in atTop, ∀ h, ‖a k h‖ ≤ 2) :
    (∃ E : ℕ, 1 ≤ E ∧ ∀ᶠ k in atTop, coefficientEnergy (a k) ≤ (k : ℝ) ^ E) ↔
    (∃ F : ℕ, 1 ≤ F ∧ ∀ᶠ k in atTop, ∀ j ≤ b * k, gridThreshold j ^ 2 *
      (coefficientCount (a k) (gridThreshold j) : ℝ) ≤ (k : ℝ) ^ F) := by
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, ?_⟩
    filter_upwards [h] with k hk
    intro j _
    exact (coefficient_count_markov (a k) (gridThreshold_pos j).le).trans hk
  · rintro ⟨F, hF, h⟩
    refine ⟨F + 2, by omega, ?_⟩
    filter_upwards [ha, h, eventually_ge_atTop (4 * b + 5)] with k hak hg hk
    have hconst : 4 * (b : ℝ) + 5 ≤ (k : ℝ) := by exact_mod_cast hk
    refine (coefficient_energy_grid_polynomial (a k) (by omega) hak hg).trans ?_
    calc
      (4 * (b : ℝ) + 5) * (k : ℝ) ^ (F + 1) ≤ (k : ℝ) * (k : ℝ) ^ (F + 1) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (k : ℝ) ^ (F + 2) := by rw [← pow_succ' (k : ℝ) (F + 1)]

end AlgebraicNormality.Analytic

end
