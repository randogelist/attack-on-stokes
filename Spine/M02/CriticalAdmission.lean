import Spine.M01.CriticalStokes
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
P04C — critical response gauge. beta is the bounded bilinear response
constant; q is the norm of the ACTUAL propagated defect.
No universal admission or existence of a native response is asserted.
-/

namespace AttackOnStokes

def criticalResponseGauge (beta q : ℝ) : ℝ := 4 * beta * q

def StrictCriticalAdmission (beta q : ℝ) : Prop :=
  0 ≤ beta ∧ 0 ≤ q ∧ criticalResponseGauge beta q < 1

/-- A finite GP upper estimate for the actual squared response certifies
strict admission. Tail and native-response calibration are separate inputs. -/
theorem criticalAdmission_of_momentBound (beta q m : ℝ)
    (hb : 0 ≤ beta) (hq : 0 ≤ q)
    (hm : q ^ 2 ≤ m) (hpass : 16 * beta ^ 2 * m < 1) :
    StrictCriticalAdmission beta q := by
  refine ⟨hb, hq, ?_⟩
  unfold criticalResponseGauge
  have hsq : (4 * beta * q) ^ 2 < 1 := by
    calc
      (4 * beta * q) ^ 2 = 16 * beta ^ 2 * q ^ 2 := by ring
      _ ≤ 16 * beta ^ 2 * m :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ < 1 := hpass
  by_contra! hn
  have hh := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ 4 * beta * q + 1 by linarith)
  nlinarith only [hh, hsq]

/-- The closed ball of radius 2q is invariant under the quadratic
majorant whenever the response gauge is strictly subunit. -/
theorem criticalAdmission_ballMajorant (beta q : ℝ)
    (ha : StrictCriticalAdmission beta q) :
    q + beta * (2 * q) ^ 2 ≤ 2 * q := by
  obtain ⟨_, hq, hpass⟩ := ha
  unfold criticalResponseGauge at hpass
  have hh := mul_le_mul_of_nonneg_right hpass.le hq
  nlinarith only [hh]

/-- The same gauge controls the quadratic Lipschitz majorant on that ball. -/
theorem criticalAdmission_lipschitzMajorant (beta q x z : ℝ)
    (ha : StrictCriticalAdmission beta q)
    (hx : x ≤ 2 * q) (hz : z ≤ 2 * q) :
    beta * (x + z) < 1 := by
  obtain ⟨hb, _, hpass⟩ := ha
  unfold criticalResponseGauge at hpass
  calc
    beta * (x + z) ≤ beta * (2 * q + 2 * q) :=
      mul_le_mul_of_nonneg_left (add_le_add hx hz) hb
    _ = 4 * beta * q := by ring
    _ < 1 := hpass

end AttackOnStokes
