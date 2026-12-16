import BKQRH_OZDI.Asymptotic.Spine.Diagonal
namespace BKQRH_OZDI.Asymptotic
open BKQ BKQ.RHRamanujan
-- The data must eventually be constructed from the native kernel.
-- This abstract interface alone is equivalent to nonvanishing.
def CX_RANK_TRANSPORT : Prop :=
  AllOddIrrational → ∀ P : Phase.Probe, P ≠ 0 →
    ∃ (y : ℂ) (tail decay : ℝ),
      ‖Phase.value P - y‖ ≤ tail + decay ∧
      tail + decay < ‖y‖
theorem extension_of_rank (h : CX_RANK_TRANSPORT) :
    BKQRH_EXTENSION := by
  intro ho
  apply Phase.statement_of_certificate
  intro P hp
  obtain ⟨y, t, d, hs, hg⟩ := h ho P hp
  refine ⟨fun z => 1-z, 1-y, t+d, by simp, ?_, ?_⟩
  · have he : (1 - Phase.value P) - (1 - y) =
        -(Phase.value P - y) := by ring
    rw [he, norm_neg]
    exact hs
  · have he : (1 : ℂ) - (1-y) = y := by ring
    rw [he]
    exact hg
end BKQRH_OZDI.Asymptotic
