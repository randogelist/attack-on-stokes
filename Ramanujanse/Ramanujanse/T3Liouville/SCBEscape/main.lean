import Ramanujanse.T3Liouville.SCBEscape.Spine.Clock
import Ramanujanse.T3Liouville.SCBEscape.Spine.Tracks

/-! SCB forces a single-datum obstruction for the native polynomial operator.
No compact restart, varying-data limit or reverse implication is used. -/
noncomputable section
set_option autoImplicit false
open Filter SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

variable {ν : ℝ}

/-- The fixed witness version. Even the payments up to the SCB deadline
diverge. The norm conclusion holds for every sequence of larger radii. -/
theorem SCB_LIOUVILLE_ESCAPE_FOR_DATUM (hν : 0 < ν) (a : SmoothDatum)
    {eStar gamma : ℝ} {threshold : ℕ → ℝ}
    (hs : StoppedForDatum ν hν a eStar gamma threshold) :
    Tendsto (fun n => paid ν hν a n (1 / gamma)) atTop atTop ∧
    ∃ R : ℝ, 0 < R ∧
      (∀ n, (native ν).ball1 n R (initialProjection a n)) ∧
      ∀ S : ℕ → ℝ, (∀ n, R ≤ S n) →
        Tendsto (fun n => evaluationNorm ν n (S n) (initialProjection a n)) atTop atTop := by
  obtain ⟨R, hR, hx⟩ := projection_radius ν hν a
  exact ⟨stopped_paid_escape (T := 1 / gamma) hs le_rfl, R, hR, hx,
    projection_norm_escape ν hν a (stopped_total_escape hs) hR hx⟩

/-- One smooth datum and one radius work for the whole cutoff sequence. -/
theorem SCB_LIOUVILLE_ESCAPE (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ∃ (a : SmoothDatum) (R : ℝ), 0 < R ∧
      (∀ n, (native ν).ball1 n R (initialProjection a n)) ∧
      Tendsto (fun n => evaluationNorm ν n R (initialProjection a n)) atTop atTop := by
  obtain ⟨_, a, eStar, gamma, threshold, hstop⟩ := hs
  obtain ⟨_, R, hR, hx, he⟩ := SCB_LIOUVILLE_ESCAPE_FOR_DATUM hν a hstop
  exact ⟨a, R, hR, hx, he (fun _ : ℕ => R) (fun _ => le_rfl)⟩

/-- The order of the quantifiers matters. The test sequence is chosen
before the requested budget. The signed evaluations tend to positive infinity. -/
theorem SCB_LIOUVILLE_COUNTERTESTS (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ∃ (a : SmoothDatum) (R : ℝ) (p : ℕ → Poly Axis), 0 < R ∧
      (∀ n, (native ν).ball1 n R (initialProjection a n)) ∧
      (∀ n, (native ν).UnitTest ν n (R + (n : ℝ)) (p n)) ∧
      (∀ n, (native ν).UnitTest ν n R (p n)) ∧
      (∀ S : ℝ, 0 < S → ∀ᶠ n : ℕ in atTop, (native ν).UnitTest ν n S (p n)) ∧
      Tendsto (fun n => (p n).eval (readAxis (initialProjection a n))) atTop atTop := by
  obtain ⟨a, R, hR, hx, he⟩ := SCB_LIOUVILLE_ESCAPE hν hs
  obtain ⟨p, hp⟩ := projection_tests_of_escape ν hν a hR hx he
  exact ⟨a, R, p, hR, hx, hp⟩

/-- On every fixed energy ball, the weighted generator bound tends to zero
while evaluation at the projected datum is eventually exactly one. -/
theorem SCB_LIOUVILLE_NORMALIZED (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ∃ (a : SmoothDatum) (R : ℝ) (w : ℕ → Poly Axis), 0 < R ∧
      (∀ n, (native ν).ball1 n R (initialProjection a n)) ∧
      (∀ n, 4 ≤ (w n).order) ∧
      (∀ᶠ n : ℕ in atTop, (w n).eval (readAxis (initialProjection a n)) = 1) ∧
      ∀ S : ℝ, 0 < S → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, (native ν).Controls ν n S (w n) ε := by
  obtain ⟨a, R, p, hR, hx, _, hu, hballs, he⟩ := SCB_LIOUVILLE_COUNTERTESTS hν hs
  obtain ⟨w, hw⟩ := (native ν).normalize_escaping hν (initialProjection a) p
    (fun n => (hu n).1) hballs he
  exact ⟨a, R, w, hR, hx, hw⟩

/-- Recover the obstruction directly by testing the proposed inequality. -/
theorem SCB_NOT_CX_VIA_ESCAPE (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ¬ CX_LIOUVILLE ν := by
  obtain ⟨a, R, w, hR, hx, ho, hv, hc⟩ := SCB_LIOUVILLE_NORMALIZED hν hs
  exact (native ν).not_estimate_of_normalized (ν := ν)
    (x := initialProjection a) (w := w)
    hR hx ho hv (hc R hR)

end T3Liouville
end
