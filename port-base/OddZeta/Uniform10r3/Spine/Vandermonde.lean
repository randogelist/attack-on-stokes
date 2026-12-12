import OddZeta.Uniform10r3.Spine.Fourier

/-!
The finite Fourier sum on ordered pairs of distinct indices. The phases need
not be distinct. The four leading frequencies keep their quadratic terms.
The remaining nonnegative weights contribute only a diagonal correction.
-/
noncomputable section

namespace UniformOddZeta.Fourier

open Real
open scoped BigOperators

set_option maxHeartbeats 800000

variable {ι : Type*} [DecidableEq ι]

def pairSum (s : Finset ι) (φ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, (cos (φ i + φ j) + cos (φ i - φ j))

/-- Off-diagonal version of the cosine addition formula. -/
theorem ordered_cosine_sum (s : Finset ι) (φ : ι → ℝ) :
    pairSum s φ =
      2 * ((∑ i ∈ s, cos (φ i)) ^ 2 - ∑ i ∈ s, cos (φ i) ^ 2) := by
  unfold pairSum
  calc
    _ = ∑ i ∈ s, ((2 * (∑ j ∈ s, cos (φ j))) * cos (φ i) -
          2 * cos (φ i) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h := Finset.add_sum_erase s (fun j => cos (φ j)) hi
      calc
        _ = ∑ j ∈ s.erase i, (2 * cos (φ i)) * cos (φ j) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Real.cos_add, Real.cos_sub]
          ring
        _ = _ := by
          rw [← Finset.mul_sum, ← h]
          ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

theorem pair_lower (s : Finset ι) (φ : ι → ℝ) :
    2 * ((∑ i ∈ s, cos (φ i)) ^ 2 - (s.card : ℝ)) ≤ pairSum s φ := by
  have hd : (∑ i ∈ s, cos (φ i) ^ 2) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        linarith only [Real.sin_sq_add_cos_sq (φ i), sq_nonneg (sin (φ i))]
      _ = _ := by simp
  rw [ordered_cosine_sum]
  linarith only [hd]

/-- At each retained frequency, increase its smoothed weight w to t,
paying at most 2(t - w) times the squared number of nodes. -/
theorem retained_mode (s : Finset ι) (φ : ι → ℝ) (w t : ℝ)
    (hw : 0 ≤ w) (ht : w ≤ t) :
    2 * t * (∑ i ∈ s, cos (φ i)) ^ 2 -
      2 * w * (s.card : ℝ) - 2 * (t - w) * (s.card : ℝ) ^ 2 ≤
        w * pairSum s φ := by
  have hu : (∑ i ∈ s, cos (φ i)) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => Real.cos_le_one (φ i)
      _ = _ := by simp
  have hl : -(s.card : ℝ) ≤ ∑ i ∈ s, cos (φ i) := by
    calc
      _ = ∑ _i ∈ s, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Real.neg_one_le_cos (φ i)
  have he := mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
  have hp := mul_le_mul_of_nonneg_left (pair_lower s φ) hw
  linear_combination hp + 2 * he

/-- The diagonal error for any finite tail. -/
theorem tail_lower {α : Type*} (s : Finset ι) (J : Finset α)
    (φ : α → ι → ℝ) (w : α → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j) :
    -(2 * (s.card : ℝ)) * (∑ j ∈ J, w j) ≤
      ∑ j ∈ J, w j * pairSum s (φ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  have hp : -(2 * (s.card : ℝ)) ≤ pairSum s (φ j) := by
    linarith only [pair_lower s (φ j), sq_nonneg (∑ i ∈ s, cos (φ j i))]
  rw [mul_comm _ (w j)]
  exact mul_le_mul_of_nonneg_left hp (hw j hj)

/-- Signed total of the first four terms of the smoothed cosine series. -/
def leadingPairs (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ) : ℝ :=
  ρ * pairSum s θ + (ρ ^ 2 / 2) * pairSum s (fun i => 2 * θ i) +
  (ρ ^ 3 / 3) * pairSum s (fun i => 3 * θ i) +
  (ρ ^ 4 / 4) * pairSum s (fun i => 4 * θ i)

/-- The finite pair estimate with an explicit replacement cost 8(1-ρ)K². -/
theorem leading_pairs_lower (s : Finset ι) (θ : ι → ℝ) (ρ : ℝ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    penalty (∑ i ∈ s, cos (θ i)) (∑ i ∈ s, cos (2 * θ i))
      (∑ i ∈ s, cos (3 * θ i)) (∑ i ∈ s, cos (4 * θ i)) -
      2 * (s.card : ℝ) * (ρ + ρ ^ 2 / 2 + ρ ^ 3 / 3 + ρ ^ 4 / 4) -
      8 * (1 - ρ) * (s.card : ℝ) ^ 2 ≤ leadingPairs s θ ρ := by
  have h₂ : ρ ^ 2 ≤ 1 := by
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₁ h₀
  have h₃ : ρ ^ 3 ≤ 1 := by
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₂ h₀
  have h₄ : ρ ^ 4 ≤ 1 := by
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₃ h₀
  have m₁ := retained_mode s θ ρ 1 h₀ h₁
  have m₂ := retained_mode s (fun i => 2 * θ i) (ρ ^ 2 / 2) (1 / 2)
    (by positivity) (by linarith only [h₂])
  have m₃ := retained_mode s (fun i => 3 * θ i) (ρ ^ 3 / 3) (1 / 3)
    (by positivity) (by linarith only [h₃])
  have m₄ := retained_mode s (fun i => 4 * θ i) (ρ ^ 4 / 4) (1 / 4)
    (by positivity) (by linarith only [h₄])
  have hcost : 0 ≤ ((1 - ρ) * (s.card : ℝ)) ^ 2 * (3 * ρ ^ 2 + 10 * ρ + 23) :=
    by positivity
  unfold leadingPairs penalty
  linear_combination m₁ + m₂ + m₃ + m₄ + hcost / 6

/-- Finite series version of the real estimate, with the supplied residual
E containing the Fourier truncation and the constant term correction. -/
theorem finite_series_bound {α : Type*} (s : Finset ι) (θ : ι → ℝ)
    (J : Finset α) (φ : α → ι → ℝ) (w : α → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j)
    (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (a b c d C N L E : ℝ)
    (hL : L ≤ -(s.card : ℝ) ^ 2 * log 4 - leadingPairs s θ ρ -
       (∑ j ∈ J, w j * pairSum s (φ j)) + E) :
    L + N * (∑ i ∈ s, poly a b c d ((1 + cos (θ i)) / 2)) ≤
      -(s.card : ℝ) ^ 2 * log 4 + N ^ 2 * energy a b c d C +
        N * ((s.card : ℝ) - C * N) * coeff0 a b c d +
        (E + 2 * (s.card : ℝ) * (ρ + ρ ^ 2 / 2 + ρ ^ 3 / 3 + ρ ^ 4 / 4 +
          ∑ j ∈ J, w j) + 8 * (1 - ρ) * (s.card : ℝ) ^ 2) := by
  apply finite_weight_bound s θ
  have hp := leading_pairs_lower s θ ρ h₀ h₁
  have ht := tail_lower s J φ w hw
  linear_combination hL + hp + ht

end UniformOddZeta.Fourier
