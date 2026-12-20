import AttackOnTPC.RHTPC.Spine.SmallDivisors

/-! Transfer the mean error in the arithmetic progressions to the logarithmically weighted sum. -/

set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

def meanError (X : ℕ) : ℝ :=
  ∑ d ∈ smallModuli X, |row X d - (X : ℝ) / (Nat.totient d : ℝ)|

def MeanAP : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    Real.log ((X : ℝ) + 2) * meanError X ≤ ε * (X : ℝ)

theorem bvError_le_log_mul_meanError (X : ℕ) :
    bvError X ≤ Real.log ((X : ℝ) + 2) * meanError X := by
  rw [bvError, meanError, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  unfold smallModuli at hd
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hl)
  have hdle : (d : ℝ) ≤ (X : ℝ) + 2 := by exact_mod_cast hu
  exact mul_le_mul_of_nonneg_right (Real.log_le_log hdpos hdle) (abs_nonneg _)

theorem bv_small (hm : MeanAP) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, bvError X ≤ ε * (X : ℝ) := by
  filter_upwards [hm ε he] with X hX
  exact (bvError_le_log_mul_meanError X).trans hX

end AttackOnTPC.RHTPC
