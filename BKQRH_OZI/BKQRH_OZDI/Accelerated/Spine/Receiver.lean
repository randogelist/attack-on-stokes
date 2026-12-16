import BKQRH_OZDI.Accelerated.Spine.Decay
namespace BKQRH_OZDI.Accelerated
-- Abstract integrality/decay receiver. The kernel adapter must
-- produce these hypotheses, not assume them as established facts.
theorem integer_gap (z : ℤ) (hp : 0 < (z : ℝ))
    (hs : (z : ℝ) < 1) : False := by
  have h : (0 : ℤ) < z := by exact_mod_cast hp
  have h1 : (1 : ℤ) ≤ z := by omega
  have hr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
  linarith
theorem finite_disjunction_receiver (AllRat : Prop)
    (h : AllRat → ∃ z : ℤ, 0 < (z : ℝ) ∧ (z : ℝ) < 1) :
    ¬ AllRat := by
  intro ha
  obtain ⟨z, hp, hs⟩ := h ha
  exact integer_gap z hp hs
end BKQRH_OZDI.Accelerated
