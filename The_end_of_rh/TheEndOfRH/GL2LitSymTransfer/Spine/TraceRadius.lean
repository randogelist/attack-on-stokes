import TheEndOfRH.GL2LitSymClassical.main

/-!
The scalar radius attached to a complex trace. The formulas use only
the norm and the residue cardinality. Identifying this height with the
exponent of a particular local parameter is a separate assertion.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

def traceRadius (z : ℂ) : ℝ :=
  max 1 ((‖z‖ + Real.sqrt (‖z‖ ^ 2 - 4)) / 2)

def traceHeight (q : ℕ) (z : ℂ) : ℝ :=
  Real.log (traceRadius z) / Real.log (q : ℝ)

theorem one_le_traceRadius (z : ℂ) : 1 ≤ traceRadius z :=
  le_max_left _ _

theorem traceRadius_pos (z : ℂ) : 0 < traceRadius z :=
  zero_lt_one.trans_le (one_le_traceRadius z)

theorem norm_le_two_mul_traceRadius (z : ℂ) : ‖z‖ ≤ 2 * traceRadius z := by
  have hr : (‖z‖ + Real.sqrt (‖z‖ ^ 2 - 4)) / 2 ≤ traceRadius z :=
    le_max_right _ _
  linarith only [hr, Real.sqrt_nonneg (‖z‖ ^ 2 - 4)]

theorem traceRadius_eq_one_iff (z : ℂ) : traceRadius z = 1 ↔ ‖z‖ ≤ 2 := by
  constructor
  · intro h
    simpa only [h, mul_one] using norm_le_two_mul_traceRadius z
  · intro h
    have hd : ‖z‖ ^ 2 - 4 ≤ 0 := by
      have hp := mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg z))
      nlinarith only [hp]
    rw [traceRadius, Real.sqrt_eq_zero_of_nonpos hd]
    exact max_eq_left (by linarith only [h])

theorem traceRadius_trace {z : ℂ} (hz : 2 ≤ ‖z‖) :
    ‖z‖ = traceRadius z + 1 / traceRadius z := by
  have hd : 0 ≤ ‖z‖ ^ 2 - 4 := by
    nlinarith only [hz, sq_nonneg (‖z‖ - 2)]
  have hr : 1 ≤ (‖z‖ + Real.sqrt (‖z‖ ^ 2 - 4)) / 2 := by
    linarith only [hz, Real.sqrt_nonneg (‖z‖ ^ 2 - 4)]
  have hquad : (‖z‖ - traceRadius z) * traceRadius z = 1 := by
    rw [traceRadius, max_eq_right hr]
    linear_combination -(1/4) * Real.sq_sqrt hd
  have he := (eq_div_iff (traceRadius_pos z).ne').mpr hquad
  linarith only [he]

/-- The branch r ≥ 1 selects a unique radius, including the double root. -/
theorem traceRadius_unique {z : ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hz : ‖z‖ = r + 1 / r) : traceRadius z = r := by
  have hp := zero_lt_one.trans_le hr
  have hd : 1 / r ≤ r :=
    (div_le_iff₀ hp).mpr (by nlinarith only [hr, sq_nonneg (r-1)])
  have hw : ‖z‖ ^ 2 - 4 = (r - 1 / r) ^ 2 := by
    rw [hz]
    linear_combination 4 * mul_div_cancel₀ (1 : ℝ) hp.ne'
  rw [traceRadius, hw, Real.sqrt_sq (sub_nonneg.mpr hd), hz,
    show (r + 1/r + (r - 1/r)) / 2 = r by ring, max_eq_right hr]

variable {q : ℕ}

private theorem traceBase_gt_one (hq : 2 ≤ q) : (1 : ℝ) < (q : ℝ) := by
  exact_mod_cast (show 1 < q from hq)

theorem traceHeight_nonneg (hq : 2 ≤ q) (z : ℂ) : 0 ≤ traceHeight q z :=
  div_nonneg (Real.log_nonneg (one_le_traceRadius z))
    (Real.log_pos (traceBase_gt_one hq)).le

theorem rpow_traceHeight (hq : 2 ≤ q) (z : ℂ) :
    (q : ℝ) ^ traceHeight q z = traceRadius z := by
  have hq' := traceBase_gt_one hq
  rw [traceHeight, Real.rpow_def_of_pos (zero_lt_one.trans hq'),
    mul_div_cancel₀ _ (Real.log_pos hq').ne', Real.exp_log (traceRadius_pos z)]

theorem traceHeight_eq_zero_iff (hq : 2 ≤ q) (z : ℂ) :
    traceHeight q z = 0 ↔ ‖z‖ ≤ 2 := by
  rw [← traceRadius_eq_one_iff]
  constructor
  · intro h
    rw [← rpow_traceHeight hq z, h, Real.rpow_zero]
  · intro h
    rw [traceHeight, h, Real.log_one, zero_div]

theorem traceHeight_pos_iff (hq : 2 ≤ q) (z : ℂ) :
    0 < traceHeight q z ↔ 2 < ‖z‖ := by
  constructor
  · intro h
    exact lt_of_not_ge fun hz => h.ne' ((traceHeight_eq_zero_iff hq z).mpr hz)
  · intro hz
    exact lt_of_le_of_ne (traceHeight_nonneg hq z)
      (fun he => hz.not_ge ((traceHeight_eq_zero_iff hq z).mp he.symm))

theorem traceHeight_trace {z : ℂ} (hq : 2 ≤ q) (h : 0 < traceHeight q z) :
    ‖z‖ = traceRadius z + 1 / traceRadius z :=
  traceRadius_trace ((traceHeight_pos_iff hq z).mp h).le

theorem traceHeight_unique {z : ℂ} {t : ℝ} (hq : 2 ≤ q) (ht : 0 ≤ t)
    (hz : ‖z‖ = (q : ℝ) ^ t + 1 / (q : ℝ) ^ t) :
    traceHeight q z = t := by
  have hq' := traceBase_gt_one hq
  have hr := traceRadius_unique (Real.one_le_rpow hq'.le ht) hz
  rw [traceHeight, hr, Real.log_rpow (zero_lt_one.trans hq')]
  exact (div_eq_iff (Real.log_pos hq').ne').mpr rfl

end R07GL2.LitSym
end
