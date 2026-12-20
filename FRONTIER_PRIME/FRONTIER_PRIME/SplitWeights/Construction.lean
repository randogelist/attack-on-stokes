import FRONTIER_PRIME.Spine.DiagonalRows
import FRONTIER_PRIME.SplitWeights.Gram
import FRONTIER_PRIME.SplitWeights.Mass
import FRONTIER_PRIME.SplitWeights.Price
import FRONTIER_PRIME.TripleWeights.Scale

/-! The finite weights need neither a splitting law nor a prime count.
Use the same integer sixtieth root as for the triple sieve. -/

noncomputable section
namespace FrontierPrime.SW
open FrontierPrime.TW
set_option autoImplicit false

theorem plan_indices {X J m : ℕ} (he : 2 ∣ m) (hJ : 1 ≤ J) (hX : J^20 ≤ X) :
    ∀ d ∈ (splitPlan he hJ hX).D, goodIndex m J d := by
  intro d hd
  change d ∈ (family m J).image num at hd
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
  exact num_good hs

/-- This estimate is uniform over all even m ≥ 2. -/
theorem plan_mass {X J m : ℕ} (hm : 2 ≤ m) (he : 2 ∣ m)
    (hJ : 1 ≤ J) (hX : J^20 ≤ X) (hL : 4 ≤ Real.log (X : ℝ))
    (hlog : Real.log (X : ℝ) ≤ 60 * Real.log ((J : ℝ)+1)) :
    splitScale X m ≤ 60 * splitCost X m *
      (∑ d ∈ (splitPlan he hJ hX).D, splitBeta d.primeFactors) := by
  change splitScale X m ≤ 60 * splitCost X m *
    (∑ d ∈ (family m J).image num, splitBeta d.primeFactors)
  rw [split_lift_total]
  refine scale_le_cost hm hL ?_
  rw [mul_assoc]
  exact hlog.trans
    (mul_le_mul_of_nonneg_left (split_mass_bound J m (by omega) he) (by norm_num))

/-- The diagonal certificate includes support, squarefreeness, normalization
and the exact inverse-totient Gram matrix on every pair of indices. -/
theorem split_diagonal_data : SplitDiagonalData := by
  obtain ⟨N,hN⟩ := TW.scales
  refine ⟨60, by norm_num, N, ?_⟩
  intro X hx m hmem
  obtain ⟨J,hJ,hsize,hL,hlog,_⟩ := hN X hx
  obtain ⟨hm,_,he⟩ := hmem
  rw [← pow_mul] at hsize
  have hX : J^20 ≤ X :=
    (pow_le_pow_right₀ hJ (by decide : (20 : ℕ) ≤ 3 * 20)).trans hsize
  exact ⟨splitPlan he hJ hX, fun d => splitBeta d.primeFactors,
    ⟨splitDiagonal he hJ hX⟩, plan_indices he hJ hX, plan_mass hm he hJ hX hL hlog⟩

theorem split_weights : SplitWeights :=
  split_weights_of_diagonal split_diagonal_data

end FrontierPrime.SW
end
