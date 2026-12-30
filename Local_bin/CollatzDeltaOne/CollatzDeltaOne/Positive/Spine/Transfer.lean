import CollatzDeltaOne.Positive.Spine.Reach
import CollatzDeltaOne.Prefix

/-! Transfer from one fixed residue to a lower bound for the ordinary
basin. The time of the useful residue may depend on the input estimates. -/
namespace CollatzDeltaOne.Positive
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem atNode_nonneg (t n : ℕ) : 0 ≤ Inverse.atNode t n := by
  unfold Inverse.atNode
  exact Finset.sum_nonneg fun x _ => Inverse.factor_nonneg _ _

theorem node_le {s y : ℕ} (hy : y ∈ Inverse.layer s) (t : ℕ) :
    Inverse.factor s y * Inverse.atNode t y ≤ Inverse.weight (s+t) := by
  rw [Inverse.cut]
  exact Finset.single_le_sum (f := fun z => Inverse.factor s z * Inverse.atNode t z)
    (fun z _ => mul_nonneg (Inverse.factor_nonneg s z) (atNode_nonneg t z)) hy

theorem from_node {s y : ℕ} (hy : y ∈ Inverse.layer s)
    (hh : ∃ᶠ t : ℕ in atTop, (1:ℝ)/4 ≤ Inverse.atNode t y) :
    ∃ δ : ℝ, Inverse.factor s y / (16 * drift) ≤ δ ∧
      δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  refine ⟨A / drift, ?_, hu, ht⟩
  have hh' : Inverse.factor s y * (1/4) ≤ 4 * A := by
    apply Inverse.lower_of_frequent ha
    intro ε he
    apply frequently_atTop.2
    intro N
    obtain ⟨t, hN, ht'⟩ := frequently_atTop.1 hh N
    refine ⟨s+t, hN.trans (Nat.le_add_left _ _), ?_⟩
    exact (sub_le_self _ he.le).trans ((mul_le_mul_of_nonneg_left ht'
      (Inverse.factor_nonneg s y)).trans (node_le hy t))
  rw [div_le_div_iff₀ (mul_pos (by norm_num) drift_pos) drift_pos]
  linarith only [mul_le_mul_of_nonneg_right hh' drift_pos.le]

theorem from_residue (q a : ℕ)
    (hh : ∀ y : ℕ, 0 < y → y % 3^q = a % 3^q →
      ∃ᶠ t : ℕ in atTop, (1:ℝ)/4 ≤ Inverse.atNode t y) :
    ∃ δ : ℝ, 1 / (2:ℝ)^(2 * 3^q) / (16 * drift) ≤ δ ∧
      δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨s,y,hs,hy,he⟩ := layer_onto q a
  obtain ⟨δ,hd,hu,ht⟩ := from_node hy (hh y (Inverse.layer_positive hy) he)
  refine ⟨δ, le_trans ?_ hd, hu, ht⟩
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) drift_pos.le)
  unfold Inverse.factor
  refine (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs)).trans ?_
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

end CollatzDeltaOne.Positive
