import Spine.Bridges.O4PeriodicHalfLine.Finite

/-!
Glue the periodic inverse on the half-line. The model-independent
window estimates and finite-time inverse laws are checked separately.
-/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

variable (q : ℕ)
abbrev Family := (n : ℕ) → Window q (horizon n)
def Coherent (w : Family q) : Prop :=
  ∀ (i j : ℕ) (h : i ≤ j), cut q (horizon_mono h) (w j) = w i

/-- Glue one actual half-line coordinate; the coarse factor two is
intentional. The restriction equations give uniqueness without a bound. -/
theorem glueWindows (w : Family q) (hc : Coherent q w) {C : ℝ}
    (hb : ∀ n, ‖w n‖ ≤ C) :
    ∃! z : Coordinate q, (∀ n, restriction q (horizon n) z = w n) ∧ ‖z‖ ≤ 2*C :=
  Windows.glueWindows (V q) w hc hb

/-- O4 periodic half-line inverse at every reference coordinate,
including forced reference paths. The actual finite-window inverse
responses glue uniquely, with a bound independent of the horizon. -/
theorem GGH_PERIODIC_HALF_LINE_RESPONSE
    {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) :
    ∃! z : Coordinate q,
      (∀ n : ℕ, restriction q (horizon n) z =
        (ctx q (horizon_pos n) hν).inverse
          (restriction q (horizon n) u) (restriction q (horizon n) e)) ∧
      ‖z‖ ≤ 2 * (|gain q ν ‖u‖| * ‖e‖) := by
  let w : Family q := fun n => (ctx q (horizon_pos n) hν).inverse
    (restriction q (horizon n) u) (restriction q (horizon n) e)
  have hc : Coherent q w := by
    intro i j hij
    exact (cut_inverse q (horizon_pos i) (horizon_mono hij) hν
      (restriction q (horizon j) u) (restriction q (horizon j) e)).trans
        (congrArg₂ (fun a b : Window q (horizon i) => (ctx q (horizon_pos i) hν).inverse a b)
          (cut_restriction q (horizon_mono hij) u) (cut_restriction q (horizon_mono hij) e))
  have hb (n : ℕ) : ‖w n‖ ≤ |gain q ν ‖u‖| * ‖e‖ := by
    let R := (ctx q (horizon_pos n) hν).inverse (restriction q (horizon n) u)
    have hR : ‖R‖ ≤ gain q ν ‖u‖ :=
      inverse_bound q (horizon_pos n) hν (norm_nonneg u) _ (restriction_bound q _ u)
    calc
      ‖w n‖ ≤ ‖R‖ * ‖restriction q (horizon n) e‖ := R.le_opNorm _
      _ ≤ |gain q ν ‖u‖| * ‖e‖ :=
        mul_le_mul (hR.trans (le_abs_self _)) (restriction_bound q _ e)
          (norm_nonneg _) (abs_nonneg _)
  exact glueWindows q w hc hb

/-- Bounded, real-linear half-line inverse response, constructed from
the unique glued physical finite-window responses. -/
def response {ν : ℝ} (hν : 0 < ν) (u : Coordinate q) :
    Coordinate q →L[ℝ] Coordinate q :=
  let value := fun e => (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose
  let law := fun e => (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose_spec.1
  let R : ∀ n : ℕ, Coordinate q →L[ℝ] Window q (horizon n) :=
    fun n => ((ctx q (horizon_pos n) hν).inverse
      (restriction q (horizon n) u)).comp (restriction q (horizon n))
  Windows.boundedLift (V q) R value (fun e => (law e).1)
    (2 * |gain q ν ‖u‖|) (fun e =>
      ((law e).2).trans_eq (mul_assoc 2 |gain q ν ‖u‖| ‖e‖).symm)

theorem response_restrict {ν : ℝ} (hν : 0 < ν) (u e : Coordinate q) (n : ℕ) :
    restriction q (horizon n) (response q hν u e) =
      (ctx q (horizon_pos n) hν).inverse
        (restriction q (horizon n) u) (restriction q (horizon n) e) :=
  (GGH_PERIODIC_HALF_LINE_RESPONSE q hν u e).choose_spec.1.1 n

end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
