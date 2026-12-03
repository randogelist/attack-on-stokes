import ModifiedNSE.Periodic
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Continuation along a parameter interval, with applications to global and
finite-window periodic solvability. The parameter radius is explicit. -/

namespace PriorityBase.CriticalPath
open Set ModifiedNSE

/-- If regular centers admit parameter steps of size `r exp(-action)`, a first
failure forces at least logarithmic action growth along the entire preceding
regular interval. The parameter radius already includes the slope of the path. -/
theorem first_failure_of_radius {r : ℝ} (goodAt : ℝ → Prop) (action : ℝ → ℝ)
    (hr : 0 < r)
    (step : ∀ s ∈ Icc (0 : ℝ) 1, goodAt s →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < r * Real.exp (-action s) → goodAt t)
    (start : goodAt 0) (fail : ¬ goodAt 1) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ¬ goodAt b ∧
      ∀ s ∈ Ico (0 : ℝ) b, goodAt s ∧
        Real.log (r / (b - s)) ≤ action s := by
  let bad := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ¬ goodAt t}
  have one : (1 : ℝ) ∈ bad := ⟨⟨zero_le_one, le_rfl⟩, fail⟩
  have below : BddBelow bad := ⟨0, fun _ ht => ht.1.1⟩
  let b := sInf bad
  have hb : b ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf ⟨1, one⟩ (fun _ ht => ht.1.1), csInf_le below one⟩
  have bad_b : ¬ goodAt b := by
    intro good
    have cl : b ∈ closure bad := csInf_mem_closure ⟨1, one⟩ below
    obtain ⟨t, ht, near⟩ := Metric.mem_closure_iff.mp cl _ (mul_pos hr (Real.exp_pos _))
    exact ht.2 (step b hb good t ht.1 (by simpa [Real.dist_eq, abs_sub_comm] using near))
  have bpos : 0 < b := lt_of_le_of_ne hb.1 (fun eq => bad_b (eq ▸ start))
  refine ⟨b, ⟨bpos, hb.2⟩, bad_b, ?_⟩
  intro s hs
  have inside : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hb.2⟩
  have good : goodAt s := by
    by_contra no
    exact hs.2.not_ge (csInf_le below (show s ∈ bad from ⟨inside, no⟩))
  have radius : r * Real.exp (-action s) ≤ b - s := by
    by_contra! h
    exact bad_b (step s inside good b hb ((abs_of_pos (sub_pos.mpr hs.2)).symm ▸ h))
  have gap := sub_pos.mpr hs.2
  refine ⟨good, (Real.log_le_iff_le_exp (div_pos hr gap)).mpr ((div_le_iff₀ gap).mpr ?_)⟩
  rw [Real.exp_neg, ← div_eq_mul_inv] at radius
  simpa [mul_comm] using (div_le_iff₀ (Real.exp_pos _)).mp radius

/-- A bounded action along just one sequence approaching each possible first
failure suffices. No uniformity over the entire path is assumed. -/
theorem endpoint_of_cofinal_action {r : ℝ} (goodAt : ℝ → Prop) (action : ℝ → ℝ)
    (hr : 0 < r)
    (step : ∀ s ∈ Icc (0 : ℝ) 1, goodAt s →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < r * Real.exp (-action s) → goodAt t)
    (start : goodAt 0)
    (cofinal : ∀ b ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Ico (0 : ℝ) b, goodAt s) →
      ∃ M : ℝ, ∀ ε > 0, ∃ s ∈ Ico (0 : ℝ) b, b - s < ε ∧ action s ≤ M) :
    goodAt 1 := by
  by_contra fail
  obtain ⟨b, hb, bad, lower⟩ := first_failure_of_radius goodAt action hr step start fail
  obtain ⟨M, hM⟩ := cofinal b hb fun s hs => (lower s hs).1
  obtain ⟨s, hs, near, bound⟩ := hM (r * Real.exp (-M)) (mul_pos hr (Real.exp_pos _))
  apply bad
  apply step s ⟨hs.1, hs.2.le.trans hb.2⟩ (lower s hs).1 b ⟨hb.1.le, hb.2⟩
  rw [abs_of_pos (sub_pos.mpr hs.2)]
  exact near.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg bound)) hr.le)

/-- The first failed global periodic datum, in any dimension. -/
theorem first_failure {d : ℕ} {ν r : ℝ} (a : ℝ → Physical.Field d) (action : ℝ → ℝ)
    (hr : 0 < r)
    (step : ∀ s ∈ Icc (0 : ℝ) 1, Periodic.Regular ν (a s) →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < r * Real.exp (-action s) → Periodic.Regular ν (a t))
    (start : Periodic.Regular ν (a 0)) (fail : ¬ Periodic.Regular ν (a 1)) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ¬ Periodic.Regular ν (a b) ∧
      ∀ s ∈ Ico (0 : ℝ) b, Periodic.Regular ν (a s) ∧
        Real.log (r / (b - s)) ≤ action s :=
  first_failure_of_radius (fun s => Periodic.Regular ν (a s)) action hr step start fail

/-- A bounded action along just one sequence approaching each possible first
failure suffices. No uniformity over the entire path is assumed. -/
theorem regular_of_cofinal_action {d : ℕ} {ν r : ℝ} (a : ℝ → Physical.Field d) (action : ℝ → ℝ)
    (hr : 0 < r)
    (step : ∀ s ∈ Icc (0 : ℝ) 1, Periodic.Regular ν (a s) →
      ∀ t ∈ Icc (0 : ℝ) 1, |t - s| < r * Real.exp (-action s) → Periodic.Regular ν (a t))
    (start : Periodic.Regular ν (a 0))
    (cofinal : ∀ b ∈ Ioc (0 : ℝ) 1, (∀ s ∈ Ico (0 : ℝ) b, Periodic.Regular ν (a s)) →
      ∃ M : ℝ, ∀ ε > 0, ∃ s ∈ Ico (0 : ℝ) b, b - s < ε ∧ action s ≤ M) :
    Periodic.Regular ν (a 1) :=
  endpoint_of_cofinal_action (fun s => Periodic.Regular ν (a s)) action hr step start cofinal

end PriorityBase.CriticalPath
