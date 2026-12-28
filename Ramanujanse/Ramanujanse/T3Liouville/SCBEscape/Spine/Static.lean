import Ramanujanse.T3Liouville.Spine.Total

/-!
Every member of the evaluation set is the signed value of some unit test.
This includes its distinguished zero, so selection also works at zero action.
-/
noncomputable section
set_option autoImplicit false
open Filter SingularClosure

namespace T3Liouville

private theorem realize_unit_value (ν : ℝ) (hν : 0 < ν) (n : ℕ) (R : ℝ)
    (x : FourierCoeff) {z : ℝ} (hz : z ∈ values ν n R x) :
    ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧ p.eval (readAxis x) = z := by
  change z = 0 ∨ ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧
    |p.eval (readAxis x)| = z at hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · let c : Poly Axis := .coord (0, 0, false)
    let q : Poly Axis := .mul (.mul c c) (.mul c c)
    have hq : 4 ≤ q.order := le_rfl
    refine ⟨q.scale 0, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Poly.order_scale] using hq
    · intro y _
      rw [System.L_scale, zero_mul, abs_zero]
      exact (native ν).rate_nonneg hν n y
    · rw [Poly.eval_scale, zero_mul]
  · by_cases hs : 0 ≤ p.eval (readAxis x)
    · exact ⟨p, hp, (abs_of_nonneg hs).symm⟩
    · refine ⟨p.scale (-1), ⟨?_, ?_⟩, ?_⟩
      · simpa only [Poly.order_scale] using hp.1
      · intro y hy
        rw [System.L_scale, neg_one_mul, abs_neg]
        exact hp.2 y hy
      · rw [Poly.eval_scale, neg_one_mul, abs_of_neg (lt_of_not_ge hs)]

theorem signed_above (ν : ℝ) (hν : 0 < ν) (n : ℕ) (R : ℝ) (x : FourierCoeff)
    {C : ℝ} (hlt : C < evaluationNorm ν n R x) :
    ∃ p : Poly Axis, (native ν).UnitTest ν n R p ∧ C < p.eval (readAxis x) := by
  have hs : (values ν n R x).Nonempty := ⟨0, Or.inl rfl⟩
  change C < sSup (values ν n R x) at hlt
  obtain ⟨z, hz, hnear⟩ := exists_lt_of_lt_csSup hs hlt
  obtain ⟨p, hp, he⟩ := realize_unit_value ν hν n R x hz
  rw [← he] at hnear
  exact ⟨p, hp, hnear⟩

/-- Operator-only consequence for a sequence in one fixed ball. -/
theorem LIOUVILLE_STATIC_ESCAPE (ν : ℝ) (hν : 0 < ν)
    (x : ℕ → FourierCoeff) {R : ℝ} (hR : 0 < R)
    (hx : ∀ n, (native ν).ball1 n R (x n))
    (he : Tendsto (fun n => evaluationNorm ν n R (x n)) atTop atTop) :
    (∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ p : Poly Axis,
      (native ν).UnitTest ν n R p ∧ C < p.eval (readAxis (x n))) ∧ ¬ CX_LIOUVILLE ν := by
  have ht : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ p : Poly Axis,
      (native ν).UnitTest ν n R p ∧ C < p.eval (readAxis (x n)) := by
    intro C
    filter_upwards [he.eventually_gt_atTop C] with n hn
    exact signed_above ν hν n R (x n) hn
  refine ⟨ht, ?_⟩
  intro hc
  obtain ⟨C, _, hb⟩ := (native ν).unit_of_estimate hc R hR
  obtain ⟨n, p, hp, hgt⟩ := (ht C).exists
  exact (not_le_of_gt hgt) ((le_abs_self _).trans (hb n (x n) (hx n) p hp))

end T3Liouville
end
