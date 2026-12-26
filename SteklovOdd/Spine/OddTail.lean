import Spine.HalfFull
import Spine.BandMatrix
import Spine.CosineWindow

/-! For odd cosine series the opposite ends of the half-period have
equal squared mass. The full-circle profile controls their sum. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def oddWave (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * x)

noncomputable def oddCost (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.pi / 2 * ∑ i ∈ Finset.range N, ((2 * i + 1 : ℕ) : ℝ) * (v i) ^ 2

theorem continuous_oddWave (v : ℕ → ℝ) (N : ℕ) : Continuous (oddWave v N) := by
  unfold oddWave
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem oddWave_antisymm (v : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    oddWave v N (Real.pi - x) = -oddWave v N x := by
  unfold oddWave
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ho : Odd (2 * i + 1) := ⟨i, rfl⟩
  rw [mul_sub, Real.cos_nat_mul_pi_sub, ho.neg_pow, one_pow, neg_one_mul, mul_neg]

private theorem oddWave_quarter_mass (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in symArcs t 2, (oddWave v N x) ^ 2) =
      4 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (oddWave v N x) ^ 2) := by
  let f (x : ℝ) := (oddWave v N x) ^ 2
  have hc : Continuous f := (continuous_oddWave v N).pow 2
  have he (x : ℝ) : oddWave v N (-x) = oddWave v N x := by
    simp only [oddWave, mul_neg, Real.cos_neg]
  have hp : Function.Periodic f Real.pi := by
    intro x
    have h := oddWave_antisymm v N (-x)
    rw [sub_neg_eq_add, add_comm, he] at h
    simp only [f, h, neg_sq]
  have hm : (∫ x in -(Real.pi * t / 2)..0, f x) = ∫ x in (0 : ℝ)..(Real.pi * t / 2), f x := by
    have h := intervalIntegral.integral_comp_neg f (a := 0) (b := Real.pi * t / 2)
    simpa only [f, he, neg_zero] using h.symm
  change (∫ x in symArcs t 2, f x) = 4 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), f x)
  rw [two_arc_window_integral ht hc hp, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), hm]
  ring

theorem oddWave_tail (v : ℕ → ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), (oddWave v N x) ^ 2) ≤
      oddCosRecip t * oddCost v N := by
  obtain ⟨a, hs, ha⟩ := exists_band_extension (fun i : Fin N => v i.val)
  have he (x : ℝ) : trigEval (baseMode 1 a) x = oddWave v N x := by
    rw [eval_baseMode, oddWave]
    refine (Finsupp.sum_of_support_subset a hs
      (fun j u => u * Real.cos ((modeFreq 1 j : ℝ) * x)) (fun _ _ => zero_mul _)).trans ?_
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h : a i = v i := congrFun ha ⟨i, Finset.mem_range.mp hi⟩
    simp only [h, modeFreq, Nat.mul_one]
  have hcost : dirichletEnergy (baseMode 1 a) = 2 * oddCost v N := by
    rw [band_energy_eq_matrixEnergy hs, ha, matrixEnergy, oddCost, Finset.sum_range]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h := mass_le_oddCosRecip ht a
  rw [hcost, bdryL2] at h
  simp only [he] at h
  rw [oddWave_quarter_mass v N ht] at h
  linarith only [h]

end SteklovOdd
