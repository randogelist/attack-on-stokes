import Mathlib.Data.Real.Basic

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
  have four_sq : (4 : ℝ) ^ 2 = 16 := by
    rw [pow_two]
    exact (Nat.cast_mul (α := ℝ) 4 4).symm
  have hsq : (4 * beta * q) ^ 2 < (1 : ℝ) ^ 2 := by
    rw [one_pow]
    calc
      (4 * beta * q) ^ 2 = 16 * beta ^ 2 * q ^ 2 := by
        rw [mul_pow, mul_pow, four_sq]
      _ ≤ 16 * beta ^ 2 * m :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg 16) (sq_nonneg beta))
      _ < 1 := hpass
  exact lt_of_not_ge fun hn => hsq.not_ge (pow_le_pow_left₀ zero_le_one hn 2)

private theorem two_mul_two_real : (2 : ℝ) * 2 = 4 :=
  (Nat.cast_mul (α := ℝ) 2 2).symm

/-- The closed ball of radius 2q is invariant under the quadratic
majorant whenever the response gauge is strictly subunit. -/
theorem criticalAdmission_ballMajorant (beta q : ℝ)
    (ha : StrictCriticalAdmission beta q) :
    q + beta * (2 * q) ^ 2 ≤ 2 * q := by
  obtain ⟨_, hq, hpass⟩ := ha
  unfold criticalResponseGauge at hpass
  calc
    q + beta * (2 * q) ^ 2 = q + (4 * beta * q) * q := by
      rw [mul_pow, pow_two (2 : ℝ), two_mul_two_real, pow_two]
      ac_rfl
    _ ≤ q + 1 * q := add_le_add le_rfl (mul_le_mul_of_nonneg_right hpass.le hq)
    _ = 2 * q := by rw [one_mul, two_mul]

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
    _ = beta * (4 * q) := by rw [← two_mul, ← mul_assoc (2 : ℝ) 2, two_mul_two_real]
    _ = 4 * beta * q := by ac_rfl
    _ < 1 := hpass

end AttackOnStokes
