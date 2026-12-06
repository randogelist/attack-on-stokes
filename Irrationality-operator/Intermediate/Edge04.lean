import Intermediate.Core
import Mathlib.Tactic.Positivity

/-! E04: quantitative envelopes; no arithmetic or support edge imported. -/
namespace IrrationalityOperator.Intermediate

theorem E04_envelopes_to_tail_admission (A B : ℕ → ℕ)
    (x : ℝ) (U V : ℕ → ℝ)
    (inputs : EnvelopeInputs A B x U V)
    (hp : PositiveTail A B x) : TailAdmission A B x := by
  intro ε hε
  obtain ⟨N, hN⟩ := inputs.tail_bound
  obtain ⟨M, hM⟩ := inputs.small_product ε hε
  let n := max N M
  have hD : 0 ≤ (denominator B n : ℝ) := by positivity
  have hU : 0 ≤ U n := le_trans hD (inputs.denominator_bound n)
  have hbound := mul_le_mul (inputs.denominator_bound n)
    (hN n (le_max_left N M)) (hp n).le hU
  exact ⟨n, hp n, lt_of_le_of_lt hbound (hM n (le_max_right N M))⟩

end IrrationalityOperator.Intermediate
