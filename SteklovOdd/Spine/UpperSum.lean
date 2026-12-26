import Spine.HalfScreen

/-! A one-sided quadrature rule on [0,π]. Each left sample is raised
by L times the cell width. Its error is at most 2πL times that width. -/

namespace SteklovOdd

open Set MeasureTheory

noncomputable def upperSum (f : ℝ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  let h := Real.pi / (n : ℝ)
  ∑ i ∈ Finset.range n, h * (f ((i : ℝ) * h) + L * h)

theorem upperSum_bounds {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f) (hl : 0 ≤ L)
    (hs : ∀ x y, f x ≤ f y + L * |x-y|) {n : ℕ} (hn : 0 < n) :
    (∫ x in (0 : ℝ)..Real.pi, f x) ≤ upperSum f L n ∧
      upperSum f L n ≤ (∫ x in (0 : ℝ)..Real.pi, f x) + 2 * Real.pi * L * (Real.pi / n) := by
  let h := Real.pi / (n : ℝ)
  let a := fun i : ℕ => (i : ℝ) * h
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 ≤ h := (div_pos Real.pi_pos hp).le
  have ha (i : ℕ) : a (i+1) = a i + h := by simp [a, add_mul]
  have hw (i : ℕ) : a i ≤ a (i+1) := by rw [ha]; exact le_add_of_nonneg_right hh
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ x in (0 : ℝ)..Real.pi, g x) =
        ∑ i ∈ Finset.range n, ∫ x in a i..a (i+1), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (fun i _ => hg.intervalIntegrable _ _)]
    simp only [a, h, Nat.cast_zero, zero_mul, mul_div_cancel₀ _ hp.ne']
  have hc (i : ℕ) :
      h * (f (a i) + L*h) = ∫ _ in a i..a (i+1), f (a i) + L*h := by
    rw [intervalIntegral.integral_const, smul_eq_mul, ha, add_sub_cancel_left]
  have hx (i : ℕ) {x : ℝ} (hxi : x ∈ Icc (a i) (a (i+1))) : L * |x-a i| ≤ L*h := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxi.1)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hxi.2, ha i]) hl
  constructor
  · rw [hi f hf]
    refine Finset.sum_le_sum ?_
    intro i _
    change (∫ x in a i..a (i+1), f x) ≤ h * (f (a i) + L*h)
    rw [hc]
    refine intervalIntegral.integral_mono_on (hw i) (hf.intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro x hxi
    exact (hs x (a i)).trans (add_le_add le_rfl (hx i hxi))
  · have hg : Continuous (fun x => f x + 2 * L * h) := hf.add continuous_const
    have he : (∫ x in (0 : ℝ)..Real.pi, f x + 2 * L * h) =
        (∫ x in (0 : ℝ)..Real.pi, f x) + 2 * Real.pi * L * (Real.pi / n) := by
      rw [intervalIntegral.integral_add (f := f) (g := fun _ => 2 * L * h)
        (hf.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      unfold h
      ring
    rw [← he, hi _ hg]
    refine Finset.sum_le_sum ?_
    intro i _
    change h * (f (a i) + L*h) ≤ ∫ x in a i..a (i+1), f x + 2 * L * h
    rw [hc]
    refine intervalIntegral.integral_mono_on (hw i) intervalIntegrable_const
      (hg.intervalIntegrable _ _) ?_
    intro x hxi
    have hu := hs (a i) x
    rw [abs_sub_comm] at hu
    change f (a i) + L*h ≤ f x + 2 * L * h
    linarith only [hu, hx i hxi]

end SteklovOdd
