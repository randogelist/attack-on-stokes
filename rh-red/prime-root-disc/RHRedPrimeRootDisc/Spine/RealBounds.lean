import RHRedPrimeRootDisc.Spine.Partial

/-! Cancel the exponential weight at the central cutoff. On both half
circles the contribution outside the local interval gains exp (-D*s). -/

namespace RHRedPrimeRootDisc

theorem bound_right {V D R s Q : ℝ} (hD : 0 ≤ D) (hV : D ≤ V) (hs : 0 < s)
    (hsR : s ≤ R) (hR : R < 1) (hQ : 0 ≤ Q) :
    Real.exp (V * s) * (R * (2 / 5 * (1 + s) / s * (Real.exp V) ^ (-s) +
      8 * Q * (1 + s) / s * (Real.exp (V + D)) ^ (-s))) ≤
      R * (2 / 5 * (1 + s) / s) + 32 * Q * (R / s) * Real.exp (-D * s) := by
  have hR0 := hs.trans_le hsR
  have hc : Real.exp (V * s) * (Real.exp V) ^ (-s) = 1 := by
    rw [← Real.exp_mul, ← Real.exp_add, show V * s + V * -s = 0 by ring, Real.exp_zero]
  have ht : Real.exp (V * s) * (Real.exp (V + D)) ^ (-s) = Real.exp (-D * s) := by
    rw [← Real.exp_mul, ← Real.exp_add, show V * s + (V + D) * -s = -D * s by ring]
  have h8 : 8 * (1 + s) ≤ 32 := by linarith
  calc
    _ = R * (2 / 5 * (1 + s) / s) * (Real.exp (V * s) * (Real.exp V) ^ (-s)) +
        8 * (1 + s) * Q * (R / s) *
          (Real.exp (V * s) * (Real.exp (V + D)) ^ (-s)) := by ring
    _ = R * (2 / 5 * (1 + s) / s) +
        8 * (1 + s) * Q * (R / s) * Real.exp (-D * s) := by rw [hc, ht, mul_one]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hQ) (by positivity))
      (Real.exp_pos _).le)

theorem bound_left {V D R s Q : ℝ} (hD : 0 ≤ D) (hV : D ≤ V) (hs : 0 < s)
    (hsR : s ≤ R) (hR : R < 1) (hQ : 0 ≤ Q) :
    Real.exp (V * -s) * (2 * Q + R * (8 * Q / s * (Real.exp (V - D)) ^ s +
      2 / 5 / s * (Real.exp V) ^ s)) ≤
      R * (2 / 5 * (1 + s) / s) + 32 * Q * (R / s) * Real.exp (-D * s) := by
  have hR0 := hs.trans_le hsR
  have hc : Real.exp (V * -s) * (Real.exp V) ^ s = 1 := by
    rw [← Real.exp_mul, ← Real.exp_add, show V * -s + V * s = 0 by ring, Real.exp_zero]
  have ht : Real.exp (V * -s) * (Real.exp (V - D)) ^ s = Real.exp (-D * s) := by
    rw [← Real.exp_mul, ← Real.exp_add, show V * -s + (V - D) * s = -D * s by ring]
  have hv : Real.exp (V * -s) ≤ Real.exp (-D * s) := by
    rw [Real.exp_le_exp, mul_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hV hs.le)
  have hcoef : 2 * Q ≤ 24 * Q * (R / s) :=
    (show 2 * Q ≤ 24 * Q by linarith).trans
      (le_mul_of_one_le_right (by positivity) ((one_le_div hs).mpr hsR))
  have hlocal : R * (2 / 5 / s) ≤ R * (2 / 5 * (1 + s) / s) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hs.le) hR0.le
  calc
    _ = R * (2 / 5 / s) * (Real.exp (V * -s) * (Real.exp V) ^ s) +
        2 * Q * Real.exp (V * -s) + 8 * Q * (R / s) *
          (Real.exp (V * -s) * (Real.exp (V - D)) ^ s) := by ring
    _ = R * (2 / 5 / s) + 2 * Q * Real.exp (V * -s) +
        8 * Q * (R / s) * Real.exp (-D * s) := by rw [hc, ht, mul_one]
    _ ≤ R * (2 / 5 * (1 + s) / s) + 24 * Q * (R / s) * Real.exp (-D * s) +
        8 * Q * (R / s) * Real.exp (-D * s) :=
      add_le_add (add_le_add hlocal (mul_le_mul hcoef hv (Real.exp_pos _).le (by positivity)))
        le_rfl
    _ = _ := by ring

end RHRedPrimeRootDisc
