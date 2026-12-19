import OZDI_asym.DensityOne.Shells

/-! Arithmetic form of the dyadic budget for threshold K^m. -/

noncomputable section
namespace Secondgen.Admission.OZDIAsym.DensityOne
open Filter

/-- Take T = floor(R/D) with integer D > 0. Even the extra final block
in the layout leaves at most D blocks on this shell. -/
theorem blocks_le_divisor (R D : ℕ) (hD : 0 < D) :
    R / (R / D + 1) + 1 ≤ D := by
  have hr : R < (R / D + 1) * D :=
    (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm] at hr
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hr

/-- A bound for the logarithmic cost D K^m suffices for the rounded
threshold, without taking a logarithm of a possibly zero shell cost. -/
theorem budget_of_log_cost (first : ℕ) (D K m : ℕ → ℕ)
    (hd : ∀ᶠ i : ℕ in atTop, 0 < D i)
    (hk : ∀ᶠ i : ℕ in atTop, 0 < K i)
    (h : ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
      Real.log (D i) + (m i : ℝ) * Real.log (K i) ≤ (i : ℝ) * (a * Real.log 2)) :
    ∀ a : ℝ, 0 < a → ∀ᶠ i : ℕ in atTop,
      (shellCost first (fun j => 2 ^ j / D j) (fun j => K j ^ m j) i : ℝ) ≤
        ((2 : ℝ) ^ a) ^ i := by
  intro a ha
  filter_upwards [eventually_ge_atTop first, hd, hk, h a ha] with i hi hD hK hlog
  have hc : shellCost first (fun j => 2 ^ j / D j) (fun j => K j ^ m j) i ≤ D i * K i ^ m i := by
    rw [shellCost, if_neg (not_lt.mpr hi)]
    exact Nat.mul_le_mul (blocks_le_divisor _ _ hD) (Nat.sub_le _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact hlog

end Secondgen.Admission.OZDIAsym.DensityOne

end
