import CollatzDeltaOne.JointCharges.SingleDepth.Spine.ChainPrice
import CollatzDeltaOne.JointCharges.SingleDepth.Spine.Node

/-!
Native 4.33 comparison for the ordinary hitting density.
The unconditional witness uses a long inverse path.  The 38053
specialization has an explicit, strictly smaller search region.
-/
namespace CollatzDeltaOne.JointCharges.SingleDepth
open Filter Topology CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem to_witness {p k y : ℕ} (hk : k < p)
    (ho : orbit k y = 4) (hv : (318000/1000000:ℝ) ≤ Positive.value depth y) :
    Witness (p+1) := by
  have hy : y ≤ 4 * 2^k :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (show y ∈ Inverse.layer k from (Inverse.mem_layer_iff k y).mpr ho)).1).2
  have hb : 4 * 2^k ≤ 2^(p+1) := by
    calc
      4 * 2^k = 2^(k+2) := by rw [pow_add]; ring
      _ ≤ 2^(p+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨y, hy.trans hb, k, by omega, ho, (paid_iff y).mpr
    ((by norm_num : (3:ℝ)/10 ≤ 318000/1000000).trans hv)⟩

theorem attained : Witness (pathBudget+1) := by
  obtain ⟨y, ⟨k,hk,ho⟩, hv⟩ :=
    Positive.Windows.ChainBound.estimate.high_on
      (P := fun z => ∃ k : ℕ, k < pathBudget ∧ orbit k z = 4)
      cover (show Positive.Windows.ChainBound.estimate.start ≤ depth by decide)
  exact to_witness hk ho hv

/-- This establishes the target floor from one bounded integer test. -/
theorem target_of_witness (hw : Witness 38052) :
    ∃ δ : ℝ, HasDensity δ ∧ (3:ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,hd,_,hu,_⟩ := Prefix.positive_defect
  exact ⟨δ,hd,from_witness hd hw,hu⟩

/-- An unconditional lower bound and a transfer for every shorter witness. -/
theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ δ ≤ 1 ∧
      (3:ℝ) / 2^(pathBudget+2) ≤ δ ∧
      (∀ h : ℕ, Witness h → (3:ℝ) / 2^(h+1) ≤ δ) ∧
      (Witness 38052 → (3:ℝ) / 2^38053 ≤ δ) := by
  obtain ⟨δ,hd,_,hu,_⟩ := Prefix.positive_defect
  exact ⟨δ, hd, hu, from_witness hd attained,
    fun _ hw => from_witness hd hw, fun hw => from_witness hd hw⟩

end CollatzDeltaOne.JointCharges.SingleDepth
