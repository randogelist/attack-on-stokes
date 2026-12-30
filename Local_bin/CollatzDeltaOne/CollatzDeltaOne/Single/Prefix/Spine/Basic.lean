import CollatzDeltaOne.Single.Prefix.Spine.Paths.Core

/-! A class of nodes with a lower bound uniform in every sufficiently
large depth. Its modulus and threshold are independent of the node. -/
namespace CollatzDeltaOne.Single.Prefix
set_option autoImplicit false

def ClassBound (c : ℝ) : Prop :=
  ∃ d a N : ℕ, ∀ y : ℕ, 0 < y → y ≡ a [MOD 3^d] →
    ∀ t : ℕ, N ≤ t → c ≤ Inverse.atNode t y

theorem node_eq (t y : ℕ) : Inverse.atNode t y = Spine.Paths.W t y := by
  simp only [Spine.Paths.W, Spine.Paths.op, Spine.Paths.fiber, Inverse.atNode, mul_one]

theorem node_nonneg (t y : ℕ) : 0 ≤ Inverse.atNode t y := by
  unfold Inverse.atNode
  exact Finset.sum_nonneg fun n _ => Inverse.factor_nonneg t n

theorem ClassBound.weaken {a b : ℝ} (h : ClassBound a) (hle : b ≤ a) : ClassBound b := by
  obtain ⟨d,i,N,hi⟩ := h
  exact ⟨d,i,N,fun y hy hr t ht => hle.trans (hi y hy hr t ht)⟩

end CollatzDeltaOne.Single.Prefix
