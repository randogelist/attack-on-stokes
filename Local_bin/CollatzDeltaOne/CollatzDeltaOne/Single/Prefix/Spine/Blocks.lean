import CollatzDeltaOne.Single.Prefix.Spine.Boost
import CollatzDeltaOne.Single.Spine.Blocks

/-! Supply the exact Single.BlockInput with a time-independent test
function. This is a separate corollary of the class estimate. -/
namespace CollatzDeltaOne.Single.Prefix
open CollatzUniformPrefixBound Filter Finset
set_option autoImplicit false

private theorem debit_nonneg (s : ℕ) : 0 ≤ debit s := by
  have hn : ∀ t : ℕ, 0 ≤ CollatzDeltaOne.Single.loss t := by
    intro t
    have he : 0 ≤ err t := by
      unfold err
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    unfold CollatzDeltaOne.Single.loss
    exact div_nonneg he (by positivity)
  unfold debit
  exact mul_nonneg (by positivity)
    (add_nonneg (by positivity) (sum_nonneg fun t _ => hn t))

theorem blocks_of_half (h : ClassBound (1/2)) : BlockInput := by
  classical
  obtain ⟨d,a,N,hN⟩ := h
  let f : ℕ → ℝ := fun y => if y ≡ a [MOD 3^d] then 1/2 else 0
  refine ⟨fun _ => f, Eventually.of_forall ?_⟩
  intro s
  refine ⟨⟨d,a,?_⟩,?_,?_⟩
  · intro y _ hr
    simp [f,hr]
  · intro y hy
    refine ⟨max s N,le_max_left _ _,?_⟩
    by_cases hr : y ≡ a [MOD 3^d]
    · simpa only [f,if_pos hr] using hN y hy hr (max s N) (le_max_right s N)
    · simpa only [f,if_neg hr] using node_nonneg (max s N) y
  · intro y _
    change f y - f y ≤ debit s
    rw [sub_self]
    exact debit_nonneg s

theorem blocks_of_persistent (h : ClassBound (1/14)) : BlockInput :=
  blocks_of_half (half_of_fourteenth h)

end CollatzDeltaOne.Single.Prefix
