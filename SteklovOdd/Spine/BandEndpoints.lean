import Spine.BandApprox

/-! The finite-band modulus extends to both prescribed endpoint values. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- On arcs of total length 2πα the first N modes cost at most 2Nα
times their energy. The remaining term is independent of the arc length. -/
theorem oddCosRecip_small {N : ℕ} (hN : 0 < N) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    oddCosRecip α ≤ 2 * (N : ℝ) * α + 1 / (2 * (N : ℝ) + 1) := by
  refine (oddCosRecip_le_bandProfile hN ha).trans (add_le_add ?_ le_rfl)
  apply bandProfile_le_of_mass (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hN)) ha.1).le
  intro a hs
  let C := (N : ℝ) * ∑ i ∈ a.support, (modeFreq 1 i : ℝ) * (a i) ^ 2
  let f (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous f := (analyticOnNhd_trigEval (baseMode 1 a)).continuous.pow 2
  have hC : Continuous (fun _ : ℝ => C) := continuous_const
  have hΓ : symArcs α 2 ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u (symArcs α 2) volume :=
    hu.integrableOn_Icc.mono_set (hΓ.trans Set.Ico_subset_Icc_self)
  calc
    _ ≤ ∫ _x in symArcs α 2, C :=
      integral_mono (hi hc) (hi hC) (fun x => band_pointwise hs x)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_symArcs ha (Nat.succ_pos 1),
        ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ha.1).le, energy_baseMode_formula Nat.one_pos]
      unfold C
      ring

/-- One uniform estimate on the closed interval, including the pair 0, 1. -/
theorem oddCosRecip_modulus_closed {N : ℕ} (hN : 0 < N) {α β : ℝ}
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hb : β ∈ Set.Icc (0 : ℝ) 1) :
    |oddCosRecip β - oddCosRecip α| ≤
      2 * (N : ℝ) * |β - α| + 1 / (2 * (N : ℝ) + 1) := by
  have ht : 0 ≤ 1 / (2 * (N : ℝ) + 1) :=
    (one_div_pos.mpr (add_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hN)) one_pos)).le
  have hn : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have h : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    linarith only [h]
  have aux {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
      (hxy : x ≤ y) : |oddCosRecip y - oddCosRecip x| ≤
        2 * (N : ℝ) * |y - x| + 1 / (2 * (N : ℝ) + 1) := by
    rcases hxy.lt_or_eq with h | rfl
    · rcases hy.2.lt_or_eq with hy' | hy'
      · have hyi : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt h, hy'⟩
        rcases hx.1.lt_or_eq with hx' | hx'
        · exact oddCosRecip_modulus hN ⟨hx', h.trans hy'⟩ hyi
        · rw [← hx', oddCosRecip_zero, sub_zero, sub_zero,
            abs_of_pos (oddCosRecip_bounds hyi).1, abs_of_pos hyi.1]
          exact oddCosRecip_small hN hyi
      · have hlo : x ≤ oddCosRecip x := by
          rcases hx.1.lt_or_eq with hx' | hx'
          · exact (lt_oddCosRecip ⟨hx', h.trans_le hy.2⟩).le
          · rw [← hx']
            exact oddCosRecip_zero.ge
        have hup : oddCosRecip x ≤ 1 := by
          rw [← oddCosRecip_one]
          exact oddCosRecip_monotone hx ⟨zero_le_one, le_rfl⟩ hx.2
        rw [hy', oddCosRecip_one, abs_of_nonneg (sub_nonneg.mpr hup),
          abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact (sub_le_sub (le_refl (1 : ℝ)) hlo).trans
          ((le_mul_of_one_le_left (sub_nonneg.mpr hx.2) hn).trans (le_add_of_nonneg_right ht))
    · simpa only [sub_self, abs_zero, mul_zero, zero_add] using ht
  rcases le_total α β with h | h
  · exact aux ha hb h
  · rw [abs_sub_comm, abs_sub_comm β α]
    exact aux hb ha h

end SteklovOdd
