import Spine.DiagonalTrials
import Spine.PeriodDensity
import Mathlib.Tactic.Ring

/-! Symmetric boundary sets as pullbacks of a single periodic window. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- In the coordinate `m * x`, the defining inequality has no denominator. -/
def arcWindow (α : ℝ) : Set ℝ :=
  {y | ∃ j : ℤ, |y - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α}

noncomputable def arcWindowDensity (α : ℝ) (y : ℝ) : ℝ :=
  (arcWindow α).indicator (fun _ => (1 : ℝ)) y

theorem arcWindowDensity_periodic (α : ℝ) :
    Function.Periodic (arcWindowDensity α) (2 * Real.pi) := by
  intro y
  have h : y + 2 * Real.pi ∈ arcWindow α ↔ y ∈ arcWindow α := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one,
        show y - 2 * Real.pi * ((j : ℝ) - 1) =
          y + 2 * Real.pi - 2 * Real.pi * (j : ℝ) by ring]
      exact hj
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one,
        show y + 2 * Real.pi - 2 * Real.pi * ((j : ℝ) + 1) =
          y - 2 * Real.pi * (j : ℝ) by ring]
      exact hj
  unfold arcWindowDensity
  by_cases hy : y ∈ arcWindow α
  · rw [Set.indicator_of_mem (h.mpr hy), Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (mt h.mp hy), Set.indicator_of_notMem hy]

theorem mem_symArcs_iff_window (α : ℝ) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    x ∈ symArcs α m ↔ (m : ℝ) * x ∈ arcWindow α := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h (j : ℤ) :
      |x - 2 * Real.pi * (j : ℝ) / (m : ℝ)| ≤ Real.pi * α / (m : ℝ) ↔
        |(m : ℝ) * x - 2 * Real.pi * (j : ℝ)| ≤ Real.pi * α := by
    have he : (m : ℝ) * (x - 2 * Real.pi * (j : ℝ) / (m : ℝ)) =
        (m : ℝ) * x - 2 * Real.pi * (j : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hm'.ne']
    rw [← he, abs_mul, abs_of_pos hm', le_div_iff₀ hm', mul_comm _ (m : ℝ)]
  exact ⟨fun hmem => (exists_congr h).mp hmem.2,
    fun hmem => ⟨hx, (exists_congr h).mpr hmem⟩⟩

/-- An exact pointwise identity, including both closed ends of each arc. -/
theorem diskDensity_symArcs_window (α : ℝ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    diskDensity (symArcs α m) x = arcWindowDensity α ((m : ℝ) * x) := by
  have hp : Function.Periodic (fun t : ℝ => arcWindowDensity α ((m : ℝ) * t))
      (2 * Real.pi) := by
    intro t
    change arcWindowDensity α ((m : ℝ) * (t + 2 * Real.pi)) =
      arcWindowDensity α ((m : ℝ) * t)
    rw [mul_add]
    exact (arcWindowDensity_periodic α).nat_mul m ((m : ℝ) * t)
  have he : arcWindowDensity α ((m : ℝ) * x) =
      arcWindowDensity α ((m : ℝ) * toIcoMod Real.two_pi_pos 0 x) := by
    simpa only [toIcoMod_add_toIcoDiv_zsmul] using
      hp.zsmul (toIcoDiv Real.two_pi_pos 0 x) (toIcoMod Real.two_pi_pos 0 x)
  have hy : toIcoMod Real.two_pi_pos 0 x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using toIcoMod_mem_Ico Real.two_pi_pos 0 x
  have h := mem_symArcs_iff_window α hm hy
  rw [he]
  unfold diskDensity arcWindowDensity
  by_cases hmem : toIcoMod Real.two_pi_pos 0 x ∈ symArcs α m
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (h.mp hmem)]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt h.mpr hmem)]

theorem diskDensity_symArcs_periodic (α : ℝ) {m : ℕ} (hm : 0 < m) :
    Function.Periodic (diskDensity (symArcs α m)) (2 * Real.pi / (m : ℝ)) := by
  intro x
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [diskDensity_symArcs_window α hm, diskDensity_symArcs_window α hm,
    mul_add, mul_div_cancel₀ _ hm'.ne']
  exact arcWindowDensity_periodic α _

theorem diskDensity_symArcs_dilate (α : ℝ) {r : ℕ} (hr : 0 < r) (x : ℝ) :
    diskDensity (symArcs α (2 * r)) x = diskDensity (symArcs α 2) ((r : ℝ) * x) := by
  rw [diskDensity_symArcs_window α (Nat.mul_pos (Nat.succ_pos 1) hr),
    diskDensity_symArcs_window α (Nat.succ_pos 1), Nat.cast_mul, mul_assoc]

/-- The change of variable expands the interval to exactly `r` full periods. -/
theorem integral_periodic_nat_dilate {r : ℕ} (hr : 0 < r) {T : ℝ} {f : ℝ → ℝ}
    (hp : Function.Periodic f T) (hi : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ x in (0 : ℝ)..T, f ((r : ℝ) * x)) = ∫ x in (0 : ℝ)..T, f x := by
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h : (∫ x in (0 : ℝ)..(r : ℝ) * T, f x) =
      (r : ℝ) * ∫ x in (0 : ℝ)..T, f x := by
    simpa only [zero_add, zsmul_eq_mul, Int.cast_natCast] using
      hp.intervalIntegral_add_zsmul_eq (r : ℤ) 0 hi
  rw [intervalIntegral.integral_comp_mul_left f hr'.ne', mul_zero, h,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr'.ne', one_mul]

theorem symArcs_integral_dilate (α : ℝ) {r : ℕ} (hr : 0 < r) {g : ℝ → ℝ}
    (hc : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) :
    (∫ x in symArcs α (2 * r), g ((r : ℝ) * x)) = ∫ x in symArcs α 2, g x := by
  have hs (m : ℕ) : symArcs α m ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  rw [← diskDensity_mul_integral (hs (2 * r)) (measurableSet_symArcs α (2 * r))
      (fun x => g ((r : ℝ) * x)),
    ← diskDensity_mul_integral (hs 2) (measurableSet_symArcs α 2) g]
  simp_rw [diskDensity_symArcs_dilate α hr]
  exact integral_periodic_nat_dilate hr ((diskDensity_periodic (symArcs α 2)).mul hp)
    (diskDensity_mul_integrable (measurableSet_symArcs α 2) hc)

end SteklovOdd
