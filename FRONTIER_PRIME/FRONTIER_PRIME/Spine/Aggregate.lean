import FRONTIER_PRIME.Spine.PairErrors
import FRONTIER_PRIME.Spine.Weights
import FRONTIER_PRIME.Spine.Dyadic

/-! The analytic estimates for a single row are summed with their actual
multiplier dependence. The first target pays two harmonic sums, the second one. -/
noncomputable section
namespace FrontierPrime

def unitCost (b X : ℕ) : ℝ := (X : ℝ) / Real.log (X : ℝ) ^ b

theorem unitCost_nonneg {X : ℕ} (hL : 4 ≤ Real.log (X : ℝ)) (b : ℕ) :
    0 ≤ unitCost b X :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) b)

def tripleCost (X a b : ℕ) : ℝ := unitCost 3 X * (price a * price b)
def splitCost (X m : ℕ) : ℝ := unitCost 2 X * price m

theorem price_at_cap :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → 4 ≤ Real.log (X : ℝ) →
      (∑ i ∈ Finset.Icc 1 (cap X), price i) ≤ K * Real.log (Real.log (X : ℝ)) := by
  obtain ⟨A,hA,h⟩ := price_sum
  refine ⟨A * 6, by positivity, ?_⟩
  intro X hx hl
  refine (h _ (cap_pos hx hl)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (log_cap_le hx hl) hA.le

theorem sum_pairs (B : ℕ) :
    (∑ z ∈ multiplierPairs B, price z.1 * price z.2)
      ≤ (∑ i ∈ Finset.Icc 1 B, price i)^2 := by
  let I := Finset.Icc 1 B
  have hs : multiplierPairs B ⊆ I.product I := by
    rintro ⟨a,b⟩ h
    obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,_⟩ := mem_multiplierPairs.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,ha'⟩,
      Finset.mem_Icc.mpr ⟨by omega,hb'⟩⟩
  calc
    _ ≤ ∑ z ∈ I.product I, price z.1 * price z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
        mul_nonneg (price_nonneg _) (price_nonneg _))
    _ = _ := by
      rw [Finset.sum_product, pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]

theorem sum_even {X : ℕ} (hx : 1 ≤ X) (hl : 4 ≤ Real.log (X : ℝ)) :
    (∑ i ∈ (Finset.Icc 2 (topM X)).filter (fun m => 2 ∣ m), price i)
      ≤ ∑ i ∈ Finset.Icc 1 (cap X), price i := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => price_nonneg _)
  intro i hi
  obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  exact Finset.mem_Icc.mpr ⟨by omega, hi2.trans (topM_le_cap hx hl)⟩

end FrontierPrime
end
