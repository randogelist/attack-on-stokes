import Ramanujanse.T3Liouville.SCBEscape.Spine.Projection
import Ramanujanse.T3Liouville.SCBEscape.Spine.Selection
import Ramanujanse.T3Liouville.SCBEscape.Spine.Normalize

/-! Select one sequence before asking for a budget or a fixed test radius. -/
noncomputable section
set_option autoImplicit false
open Filter SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

/-- At every cutoff test on the larger radius R+n. The exact action identity
at both radii lets us approximate the smaller ball's norm at the same time. -/
theorem select_projection_track (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {R : ℝ} (hR : 0 < R) (hx : ∀ n, (native ν).ball1 n R (initialProjection a n)) :
    ∃ p : ℕ → Poly Axis, ∀ n : ℕ,
      (native ν).UnitTest ν n (R + (n : ℝ)) (p n) ∧
      (p n).eval (readAxis (initialProjection a n)) ≤ evaluationNorm ν n R (initialProjection a n) ∧
      evaluationNorm ν n R (initialProjection a n) - 1 / ((n : ℝ) + 1) <
        (p n).eval (readAxis (initialProjection a n)) := by
  have hall : ∀ n : ℕ, ∃ p : Poly Axis,
      (native ν).UnitTest ν n (R + (n : ℝ)) p ∧
      p.eval (readAxis (initialProjection a n)) ≤ evaluationNorm ν n R (initialProjection a n) ∧
      evaluationNorm ν n R (initialProjection a n) - 1 / ((n : ℝ) + 1) <
        p.eval (readAxis (initialProjection a n)) := by
    intro n
    have hle : R ≤ R + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hlarge : (native ν).ball1 n (R + (n : ℝ)) (state ν hν a n 0) := by
      rw [← projection_eq_initial ν hν a n]
      exact ⟨(hx n).1, (hx n).2.trans (pow_le_pow_left₀ hR.le hle 2)⟩
    obtain ⟨p, hp, hlo, hhi⟩ := select_unit_near ν hν a n (hR.trans_le hle)
      (ball1_to_ball0 ν hlarge) (by positivity : 0 < 1 / ((n : ℝ) + 1))
    rw [projection_norm_eq ν hν a hR n (hx n), projection_eq_initial ν hν a n]
    exact ⟨p, hp, hhi, hlo⟩
  exact Classical.axiomOfChoice hall

/-- Divergence as n tends to infinity, without extracting a subsequence. -/
theorem projection_tests_of_escape (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {R : ℝ} (hR : 0 < R) (hx : ∀ n, (native ν).ball1 n R (initialProjection a n))
    (he : Tendsto (fun n => evaluationNorm ν n R (initialProjection a n)) atTop atTop) :
    ∃ p : ℕ → Poly Axis,
      (∀ n, (native ν).UnitTest ν n (R + (n : ℝ)) (p n)) ∧
      (∀ n, (native ν).UnitTest ν n R (p n)) ∧
      (∀ S : ℝ, 0 < S → ∀ᶠ n : ℕ in atTop, (native ν).UnitTest ν n S (p n)) ∧
      Tendsto (fun n => (p n).eval (readAxis (initialProjection a n))) atTop atTop := by
  obtain ⟨p, hp⟩ := select_projection_track ν hν a hR hx
  have hunit : ∀ n, (native ν).UnitTest ν n (R + (n : ℝ)) (p n) :=
    fun n => (hp n).1
  refine ⟨p, hunit, ?_, (native ν).eventually_unit_of_expanding hR p hunit, ?_⟩
  · intro n
    exact (native ν).unit_on_smaller_ball (hunit n) hR.le
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · apply tendsto_atTop.mpr
    intro C
    filter_upwards [he.eventually_gt_atTop (C + 1)] with n hn
    have hsmall : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hle : C ≤ evaluationNorm ν n R (initialProjection a n) - 1 / ((n : ℝ) + 1) :=
      le_sub_iff_add_le.mpr ((add_le_add (le_refl C) hsmall).trans hn.le)
    exact hle.trans (hp n).2.2.le

end T3Liouville
end
