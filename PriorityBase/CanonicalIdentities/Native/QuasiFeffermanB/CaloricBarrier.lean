-- The downstream caloric constants use the real square-root calibration.
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! Quadratic barriers for the scalar caloric trajectory. At zero heat budget
the gain either vanishes or is at least one; continuity rules out the second
regime on the time interval. -/

set_option autoImplicit false

open Set

namespace QuasiFeffermanB

/-- A continuous trajectory starting below an unattained level stays below
it on the full interval, including its endpoint. -/
private theorem below_of_no_hit (Y : ℝ → ℝ) (level T : ℝ)
    (hcont : ContinuousOn Y (Icc 0 T)) (hstart : Y 0 < level)
    (miss : ∀ t ∈ Icc (0 : ℝ) T, Y t ≠ level) :
    ∀ t ∈ Icc (0 : ℝ) T, Y t < level := by
  intro t ht
  apply lt_of_not_ge
  intro crossed
  have sub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨s, hs, hit⟩ := intermediate_value_Icc ht.1 (hcont.mono sub) ⟨hstart.le, crossed⟩
  exact miss s (sub hs) hit

/-- A continuous scalar trajectory starting below a strict barrier cannot cross
that barrier while satisfying its quadratic estimate. -/
theorem CONTINUOUS_QUADRATIC_BARRIER
    (X : ℝ → ℝ) (h b R T : ℝ)
    (hcont : ContinuousOn X (Icc 0 T))
    (hzero : X 0 < R)
    (hbarrier : h + b * R ^ 2 < R)
    (hquad : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ h + b * (X t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, X t < R := by
  apply below_of_no_hit X R T hcont hzero
  intro t ht hXt
  have bound := hquad t ht
  rw [hXt] at bound
  exact hbarrier.not_ge bound

/-- The positive heat-budget case gives the explicit bound X<2h. -/
theorem QUADRATIC_BARRIER_LT_TWO_HEAT_BUDGET
    (X : ℝ → ℝ) (h b T : ℝ) (hh : 0 < h)
    (hsmall : 4 * b * h < 1)
    (hcont : ContinuousOn X (Icc 0 T))
    (hzero : X 0 = 0)
    (hquad : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ h + b * (X t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, X t < 2 * h := by
  apply CONTINUOUS_QUADRATIC_BARRIER X h b (2 * h) T hcont
  · rw [hzero, two_mul]
    exact add_pos hh hh
  · calc
      h + b * (2 * h) ^ 2 = h + (4 * b * h) * h := by ring
      _ < h + 1 * h := add_lt_add_right (mul_lt_mul_of_pos_right hsmall hh) h
      _ = 2 * h := by rw [one_mul, two_mul]
  · exact hquad

/-- A nonnegative continuous quadratic trajectory with zero heat budget is
identically zero. -/
theorem QUADRATIC_BARRIER_ZERO_HEAT_BUDGET
    (X : ℝ → ℝ) (b T : ℝ) (hb : 0 < b)
    (hcont : ContinuousOn X (Icc 0 T))
    (hzero : X 0 = 0)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ X t)
    (hquad : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ b * (X t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, X t = 0 := by
  -- At positive X the inequality cancels to 1 ≤ bX. Thus the continuous
  -- gain bX has only two possible regimes: zero, or at least one.
  have gain_gap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : b * X t = 0 ∨ 1 ≤ b * X t := by
    rcases eq_or_lt_of_le (hnonneg t ht) with hx | hx
    · exact Or.inl (by rw [← hx, mul_zero])
    · right
      apply le_of_mul_le_mul_right _ hx
      simpa only [one_mul, mul_assoc, sq] using hquad t ht
  have below : ∀ t ∈ Icc (0 : ℝ) T, b * X t < 1 / 2 := by
    apply below_of_no_hit (fun t => b * X t) (1 / 2) T (hcont.const_mul b)
    · simpa only [hzero, mul_zero] using (one_half_pos : (0 : ℝ) < 1 / 2)
    · intro t ht hit
      rcases gain_gap t ht with zero | large
      · exact one_half_pos.ne' (hit.symm.trans zero)
      · exact one_half_lt_one.not_ge (hit ▸ large)
  intro t ht
  have hz := (gain_gap t ht).resolve_right fun large =>
    (below t ht).not_ge (one_half_lt_one.le.trans large)
  exact (mul_eq_zero.mp hz).resolve_left hb.ne'

/-- The uniform 2h barrier, including the zero datum case. -/
theorem QUADRATIC_BARRIER_LE_TWO_HEAT_BUDGET
    (X : ℝ → ℝ) (h b T : ℝ) (hh : 0 ≤ h) (hb : 0 < b)
    (hsmall : 4 * b * h < 1)
    (hcont : ContinuousOn X (Icc 0 T))
    (hzero : X 0 = 0)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ X t)
    (hquad : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ h + b * (X t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, X t ≤ 2 * h := by
  rcases eq_or_lt_of_le hh with heat_zero | heat_pos
  · subst h
    intro t ht
    have hz := QUADRATIC_BARRIER_ZERO_HEAT_BUDGET X b T hb hcont hzero hnonneg
      (fun r hr => by simpa only [zero_add] using hquad r hr) t ht
    simp only [hz, mul_zero, le_refl]
  · exact fun t ht =>
      (QUADRATIC_BARRIER_LT_TWO_HEAT_BUDGET X h b T heat_pos hsmall hcont hzero hquad t ht).le

/-- Squaring the barrier gives the exact caloric integral budget factor 4. -/
theorem QUADRATIC_BARRIER_SQUARE_BUDGET
    (X : ℝ → ℝ) (h b T : ℝ) (hh : 0 ≤ h) (hb : 0 < b)
    (hsmall : 4 * b * h < 1)
    (hcont : ContinuousOn X (Icc 0 T))
    (hzero : X 0 = 0)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ X t)
    (hquad : ∀ t ∈ Icc (0 : ℝ) T, X t ≤ h + b * (X t) ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, (X t) ^ 2 ≤ 4 * h ^ 2 := by
  intro t ht
  calc
    (X t) ^ 2 ≤ (2 * h) ^ 2 := pow_le_pow_left₀ (hnonneg t ht)
      (QUADRATIC_BARRIER_LE_TWO_HEAT_BUDGET X h b T hh hb hsmall hcont hzero hnonneg hquad t ht) 2
    _ = 4 * h ^ 2 := by ring

end QuasiFeffermanB
