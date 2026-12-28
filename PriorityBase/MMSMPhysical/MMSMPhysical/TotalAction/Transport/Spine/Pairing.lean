import MMSMPhysical.TotalAction.Realize.Spine.Horizon

/-! BX36. Exact scalar elimination of the signed record, including zero masses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MMSMPhysical.TotalAction.Realize.R05

variable {ν q M y z b : ℝ}

def capacity (q y z M : ℝ) : ℝ :=
  q * M * (y + 2 * Real.sqrt y * Real.sqrt (z-y))

theorem necessary (p : Pairings ν q y z b M) (hv : 0 < ν) :
    b / 2 + ν * q ^ 2 * y ≤ capacity q y z M := by
  have h := p.equation
  rw [p.divergence, p.support] at h
  unfold capacity
  linarith only [h, mul_le_mul_of_nonneg_left p.coercive hv.le,
    (abs_le.mp p.selfEstimate).1, (abs_le.mp p.bandEstimate).1,
    (abs_le.mp p.lowEstimate).1]

/-- Comparison numbers. This construction makes no assertion about
the individual physical trilinear forms. -/
def ofCapacity (hv : 0 < ν) (hq : 0 ≤ q) (hm : 0 ≤ M) (hy : 0 ≤ y)
    (h : b / 2 + ν * q ^ 2 * y ≤ capacity q y z M) :
    Pairings ν q y z b M where
  gradSquare := (capacity q y z M - b / 2) / ν
  selfPair := -(y * (q * M))
  bandPair := -(Real.sqrt y * Real.sqrt (z - y) * (q * M))
  lowPair := -(Real.sqrt y * M * (q * Real.sqrt (z - y)))
  advectHigh := 0
  lowLow := 0
  equation := by
    rw [mul_comm ν, div_mul_cancel₀ _ hv.ne']
    unfold capacity
    ring
  divergence := rfl
  support := rfl
  coercive := (le_div_iff₀ hv).mpr (by linarith only [h])
  selfEstimate := by
    rw [abs_neg]
    exact (abs_of_nonneg (mul_nonneg hy (mul_nonneg hq hm))).le
  bandEstimate := by
    rw [abs_neg]
    exact (abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (mul_nonneg hq hm))).le
  lowEstimate := by
    rw [abs_neg]
    exact (abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hm)
      (mul_nonneg hq (Real.sqrt_nonneg _)))).le

/-- (79). The algebraic equivalence even holds without nesting. -/
theorem pairings_iff (hv : 0 < ν) (hq : 0 ≤ q) (hm : 0 ≤ M) (hy : 0 ≤ y) :
    Nonempty (Pairings ν q y z b M) ↔ b / 2 + ν * q ^ 2 * y ≤ capacity q y z M :=
  ⟨fun ⟨p⟩ => necessary p hv, fun h => ⟨ofCapacity hv hq hm hy h⟩⟩

theorem half_le_capacity (hq : 0 ≤ q) (hm : 0 ≤ M) (hy : 0 ≤ y) (hz : y ≤ z) :
    1 / 2 * q * M * Real.sqrt (y * z) ≤ capacity q y z M := by
  have hc : 0 ≤ Real.sqrt y * Real.sqrt (z-y) := by positivity
  have hs : Real.sqrt z ≤ Real.sqrt y + Real.sqrt (z-y) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hy, Real.sq_sqrt (sub_nonneg.mpr hz), hc]
  rw [Real.sqrt_mul hy]
  have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg y)
  rw [mul_add, Real.mul_self_sqrt hy] at h
  calc
    _ = q * M * (Real.sqrt y * Real.sqrt z / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show Real.sqrt y * Real.sqrt z / 2 ≤ y + 2 * Real.sqrt y * Real.sqrt (z-y) by
        linarith only [h, hc, hy]) (mul_nonneg hq hm)

/-- Scalar route from the stronger half-rate in (78) to the literal r2 type. -/
def ofRate (hv : 0 < ν) (hq : 0 ≤ q) (hm : 0 ≤ M) (hy : 0 ≤ y) (hz : y ≤ z)
    (h : b / 2 + ν * q ^ 2 * y ≤ 1 / 2 * q * M * Real.sqrt (y * z)) :
    Pairings ν q y z b M :=
  ofCapacity hv hq hm hy (h.trans (half_le_capacity hq hm hy hz))

end MMSMPhysical.TotalAction.Realize.R05
end
