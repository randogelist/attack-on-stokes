import HLChan.Composite194.Spine.Harmonic

/-! Rational approximation to the normalized signed row at a representative. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace MasterPackage.HardyLittlewood.Composite194

/-- Increase the precision of the approximation to log 2 with the absolute
size of the integer row. The minus sign agrees with the real sample. -/
def ratSample (k t B : ℕ) (z : Cell) : ℚ :=
  let v := signedRow k t B z
  let R := 1 + k * 2 ^ k * v.natAbs;
  (-((ratLog R 2) ^ k / ((2 * magnitude k t * t ^ k : ℕ) : ℚ)) * (v : ℚ))

private theorem rat_gain_error (k R : ℕ) (hR : 0 < R) :
    |(ratLog R 2 : ℝ) ^ k - gain k| ≤ (k : ℝ) * 2 ^ k * (1 / (R : ℝ)) := by
  have htwo : 0 < (2 : ℕ) := by decide
  have hlo : Real.log 2 ≤ (ratLog R 2 : ℝ) := by
    simpa only [Nat.cast_ofNat] using (ratLog_bounds hR htwo).1
  have hhi : (ratLog R 2 : ℝ) ≤ 2 := by
    simpa only [Nat.cast_ofNat] using ratLog_le hR htwo
  have he : |(ratLog R 2 : ℝ) - Real.log 2| ≤ 1 / (R : ℝ) := by
    simpa only [Nat.cast_ofNat] using ratLog_error hR htwo
  have hp := prod_error (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))
    (fun _ => (ratLog R 2 : ℝ)) (fun _ => Real.log 2) (Finset.range k)
    (fun _ _ => ⟨Real.log_nonneg (by norm_num), hlo, hhi, (le_abs_self _).trans he⟩)
  simpa only [gain, Finset.prod_const, Finset.card_range] using hp

theorem ratSample_error {k t B : ℕ} (ht : 2 ≤ t) (z : Cell) :
    |(ratSample k t B z : ℝ) -
      (-(gain k / scale k t) * (signedRow k t B z : ℝ))| ≤ 1 := by
  let v := signedRow k t B z
  let R := 1 + k * 2 ^ k * v.natAbs
  have hR : 0 < R := by unfold R; omega
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hnum : (k : ℝ) * 2 ^ k * |(v : ℝ)| ≤ (R : ℝ) := by
    have hn : k * 2 ^ k * v.natAbs ≤ R := by unfold R; omega
    have hc : (k : ℝ) * 2 ^ k * (v.natAbs : ℝ) ≤ (R : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hc
    exact hc
  have hs : ((2 * magnitude k t * t ^ k : ℕ) : ℝ) = scale k t := by
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hs₁ : 1 ≤ scale k t := by
    have ht' : 0 < t := by omega
    have hn : 1 ≤ 2 * magnitude k t * t ^ k := by
      change 0 < 2 * magnitude k t * t ^ k
      unfold magnitude
      positivity
    rw [← hs]
    exact_mod_cast hn
  have hp : (((ratLog R 2) ^ k : ℚ) : ℝ) = (ratLog R 2 : ℝ) ^ k :=
    map_pow (Rat.castHom ℝ) (ratLog R 2) k
  have hcast : (ratSample k t B z : ℝ) =
      -((ratLog R 2 : ℝ) ^ k / scale k t) * (v : ℝ) := by
    change ((-((ratLog R 2) ^ k / ((2 * magnitude k t * t ^ k : ℕ) : ℚ)) *
      (v : ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_mul, Rat.cast_neg, Rat.cast_div, hp, Rat.cast_natCast, hs, Rat.cast_intCast]
  rw [hcast]
  change abs (-((ratLog R 2 : ℝ) ^ k / scale k t) * (v : ℝ) -
    (-(gain k / scale k t) * (v : ℝ))) ≤ 1
  have hid : -((ratLog R 2 : ℝ) ^ k / scale k t) * (v : ℝ) -
      (-(gain k / scale k t) * (v : ℝ)) =
      -(((ratLog R 2 : ℝ) ^ k - gain k) * (v : ℝ) / scale k t) := by ring
  have hs₀ := scale_pos k t ht
  rw [hid, abs_neg, abs_div, abs_of_pos hs₀, abs_mul, div_le_iff₀ hs₀, one_mul]
  calc
    _ ≤ (k : ℝ) * 2 ^ k * (1 / (R : ℝ)) * |(v : ℝ)| :=
      mul_le_mul_of_nonneg_right (rat_gain_error k R hR) (abs_nonneg _)
    _ = ((k : ℝ) * 2 ^ k * |(v : ℝ)|) / (R : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hR').mpr (by rw [one_mul]; exact hnum)
    _ ≤ scale k t := hs₁

end MasterPackage.HardyLittlewood.Composite194
