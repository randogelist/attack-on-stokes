import CanonicalURH.M149Transfer.Spine.Receiver

/-! Two mathematical tests for the rate interface. The first is a synthetic
case of exact cancellation. The second excludes logarithmic growth. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
open Filter

theorem cancelled_budget {D I : Type*} (T : TaylorRows D I)
    (h : ∀ i y j, (T.tables i y 2).data j true = (T.tables i y 2).data j false) :
    T.toTests.CX_M149_TRANSFER := by
  intro i y
  apply Window.budget_of_fixed
  refine ⟨2,⟨le_rfl,⟨1,rfl⟩⟩,1,?_⟩
  intro J _
  let U := T.tables i y 2
  have hs : ∀ j, U.toBlocks.slice j (unitPoly 2) = 0 :=
    fun j => U.slice_cancel j (h i y j) _
  change U.toBlocks.score J ≤ 1
  apply U.toBlocks.score_le
  intro z hz
  apply (U.toBlocks.score_bound J z hz).trans
  simp [Blocks.cost,hs]

theorem no_log_floor {D : ℕ → ℝ} (h : Sublog D) {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ j : ℕ in atTop, c * Real.log ((j : ℝ)+1) ≤ D j) : False := by
  obtain ⟨j,hg',hs,hj⟩ := (hg.and
    ((h (c/2) (half_pos hc)).and (eventually_ge_atTop (1 : ℕ)))).exists
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < Real.log ((j : ℝ)+1) := Real.log_pos (by linarith)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hc) hp)) (hg'.trans hs)

end UniversalRHTransfer
end
