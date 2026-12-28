import Ramanujanse.T3Liouville.WindowApprox.main

/-! Initial points are literal spherical projections of one smooth datum.
Their definition is independent of viscosity and of every solution path. -/
noncomputable section
set_option autoImplicit false
open Filter SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

def initialProjection (a : SmoothDatum) (n : ℕ) : FourierCoeff :=
  cutoffCoeff (n + 1) (datumFourierCoeff a.val)

theorem projection_eq_initial (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    initialProjection a n = state ν hν a n 0 := by
  funext k i
  exact ((canonicalFamily ν hν a n).initial k i).symm

theorem projection_radius (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, (native ν).ball1 n R (initialProjection a n) := by
  obtain ⟨R, hR, hinit⟩ := initial_ball ν hν a
  refine ⟨R, hR, ?_⟩
  intro n
  rw [projection_eq_initial ν hν a n]
  exact ⟨state_phase ν hν a n 0 le_rfl, hinit n⟩

theorem projection_norm_eq (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (hx : (native ν).ball1 n R (initialProjection a n)) :
    evaluationNorm ν n R (initialProjection a n) = totalAction ν hν a n := by
  rw [projection_eq_initial ν hν a n] at hx ⊢
  exact EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE hν a n hR (ball1_to_ball0 ν hx)

/-- The transfer also works on growing radii, with the same projected points. -/
theorem projection_norm_escape (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (ht : Tendsto (totalAction ν hν a) atTop atTop)
    {R : ℝ} (hR : 0 < R) (hx : ∀ n, (native ν).ball1 n R (initialProjection a n))
    (S : ℕ → ℝ) (hS : ∀ n, R ≤ S n) :
    Tendsto (fun n => evaluationNorm ν n (S n) (initialProjection a n)) atTop atTop := by
  have he : (fun n => evaluationNorm ν n (S n) (initialProjection a n)) =
      totalAction ν hν a := by
    funext n
    exact projection_norm_eq ν hν a (hR.trans_le (hS n)) n
      ⟨(hx n).1, (hx n).2.trans (pow_le_pow_left₀ hR.le (hS n) 2)⟩
  rw [he]
  exact ht

end T3Liouville
end
