import FRONTIER_PRIME.TripleWeights.Inversion
import FRONTIER_PRIME.SplitWeights.Basis

/-! Normalized coefficients for the split-prime density. The same interval
cancellation as in the three-form proof applies to this new mass. -/
noncomputable section
namespace FrontierPrime.SW
open FrontierPrime.TW
open scoped Classical
set_option autoImplicit false

def splitAbove (m J : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ family m J, if s ⊆ t then splitBeta t else 0
def splitCoef (m J : ℕ) (s : Finset ℕ) : ℝ :=
  (paritySign s * splitAbove m J s / splitMass m J) / splitG s
def splitEntry (l s : Finset ℕ) : ℝ := if l ⊆ s then splitG s else 0

variable {m J : ℕ} {l s t : Finset ℕ}

private theorem sign_abs (s : Finset ℕ) : |paritySign s| = 1 := by
  simp [paritySign, abs_pow]

private theorem sign_sq (s : Finset ℕ) : (paritySign s)^2 = 1 := by
  rw [← sq_abs, sign_abs, one_pow]

theorem split_transform (hl : l ∈ family m J) :
    (∑ s ∈ family m J, splitCoef m J s * splitEntry l s) =
      paritySign l * splitBeta l / splitMass m J := by
  calc
    _ = ∑ s ∈ family m J, (∑ t ∈ family m J,
        (if l ⊆ s ∧ s ⊆ t then paritySign s else 0) * splitBeta t) / splitMass m J := by
      refine Finset.sum_congr rfl fun s hs => ?_
      by_cases hls : l ⊆ s
      · rw [splitEntry, if_pos hls, splitCoef, div_mul_cancel₀ _ (splitG_pos (mem_family.mp hs).1).ne',
          splitAbove, Finset.mul_sum]
        apply congrArg (fun x : ℝ => x / splitMass m J)
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hst : s ⊆ t <;> simp [hls, hst]
      · simp [splitEntry, hls]
    _ = paritySign l * splitBeta l / splitMass m J := by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_eq_single_of_mem l hl]
      · rw [inner_cancel hl, if_pos rfl]
      · intro t ht hne
        rw [inner_cancel ht, if_neg hne, zero_mul]

theorem split_transform_sq (hl : l ∈ family m J) :
    (∑ s ∈ family m J, splitCoef m J s * splitEntry l s)^2 =
      (splitBeta l / splitMass m J)^2 := by
  rw [split_transform hl, div_pow, mul_pow, sign_sq, one_mul, div_pow]

theorem split_unit (hm : 2 ∣ m) (hJ : 1 ≤ J) : splitCoef m J ∅ = 1 := by
  have ha : splitAbove m J ∅ = splitMass m J := by simp [splitAbove, splitMass]
  rw [splitCoef, ha, show paritySign ∅ = 1 by simp [paritySign],
    show splitG ∅ = 1 by simp [splitG], one_mul, div_self (splitMass_pos hm hJ).ne', div_one]

theorem split_bound (hm : 2 ∣ m) (hJ : 1 ≤ J) (hs : s ∈ family m J) :
    |splitCoef m J s| ≤ (num s : ℝ) := by
  have hgood := (mem_family.mp hs).1
  have hpos := splitMass_pos hm hJ
  have hnon : 0 ≤ splitAbove m J s := by
    unfold splitAbove
    refine Finset.sum_nonneg fun t ht => ?_
    have hb := splitBeta_pos (mem_family.mp ht).1 hm
    split <;> first | exact hb.le | exact le_rfl
  have hle : splitAbove m J s ≤ splitMass m J := by
    unfold splitAbove splitMass
    refine Finset.sum_le_sum fun t ht => ?_
    have hb := splitBeta_pos (mem_family.mp ht).1 hm
    split <;> first | exact hb.le | exact le_rfl
  rw [splitCoef, abs_div, abs_div, abs_mul, sign_abs, one_mul, abs_of_nonneg hnon,
    abs_of_pos hpos, abs_of_pos (splitG_pos hgood)]
  apply (div_le_iff₀ (splitG_pos hgood)).mpr
  refine le_trans ?_ (splitG_cost hgood)
  rwa [div_le_iff₀ hpos, one_mul]

end FrontierPrime.SW
end
