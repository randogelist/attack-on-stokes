import CanonicalURH.M149Transfer.Spine.Cuspidal181

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace UniversalRHTransfer.Cuspidal181

open scoped BigOperators ComplexConjugate

noncomputable section

variable {Row : Type*}

/-- The exact rational weight of (139) at q = 1, including its strict lower cut.
The sums below impose the other two strict inequalities n < k < X. -/
def windowWeight (d j n k : ℕ) : ℚ :=
  if (Y d j : ℚ) < ratio j * (n : ℚ) then kernel d j n k else 0

theorem windowWeight_nonneg (d j n k : ℕ) : 0 ≤ windowWeight d j n k := by
  unfold windowWeight
  split
  · exact kernel_nonneg d j n k
  · exact le_rfl

theorem windowWeight_real_nonneg (d j n k : ℕ) :
    0 ≤ (windowWeight d j n k : ℝ) := by
  exact_mod_cast windowWeight_nonneg d j n k

theorem twice_real_mul_conj (a b : ℂ) :
    2 * (a * conj b).re =
      Complex.normSq a + Complex.normSq b - Complex.normSq (a - b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem pairValue_eq_mass_sub_contrast (d j n k : ℕ) (u : ℕ → ℂ) :
    pairValue d j n k u =
      (windowWeight d j n k : ℝ) * (Complex.normSq (u n) + Complex.normSq (u k)) -
      (windowWeight d j n k : ℝ) * Complex.normSq (u n - u k) := by
  rw [← mul_sub, ← twice_real_mul_conj]
  by_cases h : (Y d j : ℚ) < ratio j * (n : ℚ)
  · simp only [pairValue, windowWeight, if_pos h]
    ring
  · simp [pairValue, windowWeight, h]

/-- Sum of the two squared endpoint magnitudes over each admissible pair. -/
def endpointMass (D : Data Row) (r : Row) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X j), ∑ n ∈ Finset.range k,
    (windowWeight (D.degree r) j n k : ℝ) *
      (Complex.normSq (deltaCoeff D r n) + Complex.normSq (deltaCoeff D r k))

/-- The same weighted pairs, with the squared difference of the two values. -/
def contrast (D : Data Row) (r : Row) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X j), ∑ n ∈ Finset.range k,
    (windowWeight (D.degree r) j n k : ℝ) *
      Complex.normSq (deltaCoeff D r n - deltaCoeff D r k)

def threshold (D : Data Row) (r : Row) (j : ℕ) : ℝ :=
  max 0 (endpointMass D r j - 1)

private theorem energyNorm_nonneg (a : ℂ) : 0 ≤ Complex.normSq a := by
  rw [Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

theorem endpointMass_nonneg (D : Data Row) (r : Row) (j : ℕ) :
    0 ≤ endpointMass D r j := by
  unfold endpointMass
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg (windowWeight_real_nonneg _ _ _ _)
    (add_nonneg (energyNorm_nonneg _) (energyNorm_nonneg _))

theorem contrast_nonneg (D : Data Row) (r : Row) (j : ℕ) :
    0 ≤ contrast D r j := by
  unfold contrast
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg (windowWeight_real_nonneg _ _ _ _) (energyNorm_nonneg _)

theorem threshold_nonneg (D : Data Row) (r : Row) (j : ℕ) :
    0 ≤ threshold D r j :=
  le_max_left _ _

/-- Finite identity with one occurrence of each ordered pair n < k. -/
theorem signedBlock_eq_mass_sub_contrast (D : Data Row) (r : Row) (j : ℕ) :
    signedBlock D r j = endpointMass D r j - contrast D r j := by
  unfold signedBlock block endpointMass contrast
  simp only [pairValue_eq_mass_sub_contrast, Finset.sum_sub_distrib]

theorem signedBlock_le_one_iff (D : Data Row) (r : Row) (j : ℕ) :
    signedBlock D r j ≤ 1 ↔ threshold D r j ≤ contrast D r j := by
  rw [signedBlock_eq_mass_sub_contrast]
  unfold threshold
  constructor
  · intro h
    exact max_le (contrast_nonneg D r j) (by linarith only [h])
  · intro h
    have hl := (le_max_right (0 : ℝ) (endpointMass D r j - 1)).trans h
    linarith only [hl]

/-- The cofinal cuspidal clause of (181) using only nonnegative quantities. -/
def EnergyTest (D : Data Row) : Prop :=
  ∀ r : Row, ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ threshold D r j ≤ contrast D r j

theorem test_iff_energyTest (D : Data Row) : Test D ↔ EnergyTest D := by
  simp only [Test, EnergyTest, signedBlock_le_one_iff]

end

end UniversalRHTransfer.Cuspidal181
