import Ramanujanse.T3Liouville.SCBEscape.main

/-! Public interface, fixed-datum normalization and signed divergence at physical cutoff n+1. -/
set_option autoImplicit false
open Filter SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

#check @stopped_lifetime_le_clock
#check @paid_escape_of_late
#check @stopped_paid_escape
#check @stopped_total_escape
#check @initialProjection
#check @projection_eq_initial
#check @projection_radius
#check @projection_norm_eq
#check @projection_norm_escape
#check @signed_above
#check @LIOUVILLE_STATIC_ESCAPE
#check @select_unit_near
#check @System.unit_on_smaller_ball
#check @System.eventually_unit_of_expanding
#check @System.normalize_escaping
#check @System.not_estimate_of_normalized
#check @select_projection_track
#check @projection_tests_of_escape
#check @SCB_LIOUVILLE_ESCAPE_FOR_DATUM
#check @SCB_LIOUVILLE_ESCAPE
#check @SCB_LIOUVILLE_COUNTERTESTS
#check @SCB_LIOUVILLE_NORMALIZED
#check @SCB_NOT_CX_VIA_ESCAPE

-- Keep the supplied datum throughout. At each fixed S and ε the two bounds
-- must hold together for every sufficiently large physical cutoff.
example (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    {eStar gamma : ℝ} {threshold : ℕ → ℝ}
    (hs : StoppedForDatum ν hν a eStar gamma threshold) :
    ∃ w : ℕ → Poly Axis, (∀ n, 4 ≤ (w n).order) ∧
      ∀ S : ℝ, 0 < S → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          (w n).eval (readAxis (cutoffCoeff (n+1) (datumFourierCoeff a.val))) = 1 ∧
          ∀ y : FourierCoeff, (native ν).ball0 n S y →
            |(native ν).L n (w n) y| ≤ ε * (native ν).rate ν n y := by
  obtain ⟨_, R, hR, hx, hconv⟩ := SCB_LIOUVILLE_ESCAPE_FOR_DATUM hν a hs
  have he := hconv (fun _ : ℕ => R) (fun _ => le_rfl)
  obtain ⟨p, _, hu, hballs, hlarge⟩ := projection_tests_of_escape ν hν a hR hx he
  obtain ⟨w, ho, hv, hc⟩ := (native ν).normalize_escaping hν (initialProjection a) p
    (fun n => (hu n).1) hballs hlarge
  refine ⟨w, ho, ?_⟩
  intro S hS ε hε
  exact hv.and (hc S hS ε hε)

example (ν : ℝ) (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ∃ (a : SmoothDatum) (R : ℝ) (p : ℕ → Poly Axis), 0 < R ∧
      (∀ n, (native ν).ball1 n R (cutoffCoeff (n+1) (datumFourierCoeff a.val))) ∧
      (∀ n, (native ν).UnitTest ν n R (p n)) ∧
      ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        C < (p n).eval (readAxis (cutoffCoeff (n+1) (datumFourierCoeff a.val))) := by
  obtain ⟨a, R, p, hR, hx, _, hu, _, he⟩ := SCB_LIOUVILLE_COUNTERTESTS hν hs
  exact ⟨a, R, p, hR, hx, hu, fun C => eventually_atTop.mp (he.eventually_gt_atTop C)⟩

end T3Liouville
