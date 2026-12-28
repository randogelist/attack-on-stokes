import Ramanujanse.T3Liouville.WindowApprox.main
import Ramanujanse.T3Liouville.SCBEscape.Spine.Static

noncomputable section
set_option autoImplicit false
open SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

/-- Select a unit test within any positive tolerance of the total action,
without requiring the evaluation supremum to be attained. -/
theorem select_unit_near (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)
    {R : ℝ} (hR : 0 < R) (hx : (native ν).ball0 n R (state ν hν a n 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧
      totalAction ν hν a n - δ < p.eval (readAxis (state ν hν a n 0)) ∧
      p.eval (readAxis (state ν hν a n 0)) ≤ totalAction ν hν a n := by
  have hlt : totalAction ν hν a n - δ < evaluationNorm ν n R (state ν hν a n 0) := by
    rw [EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE hν a n hR hx]
    exact sub_lt_self _ hδ
  obtain ⟨p, hp, hlo⟩ := signed_above ν hν n R (state ν hν a n 0) hlt
  have hb : (native ν).BoundAt ν n R (state ν hν a n 0) (totalAction ν hν a n) :=
    bound_of_paid ν hν a n hx (paid_le_total ν hν a n)
  exact ⟨p, hp, hlo, (le_abs_self _).trans (hb p hp)⟩

end T3Liouville
end
