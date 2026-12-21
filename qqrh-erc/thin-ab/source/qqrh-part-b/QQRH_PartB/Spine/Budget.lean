import Mathlib.Analysis.Complex.ExponentialBounds
import QQRH_PartB.Spine.BudgetLow
import QQRH_PartB.Spine.BudgetHigh
import QQRH_PartB.Spine.BudgetMain

/-! Uniform real Gaussian bound for the actual score. The last estimate
    uses exp(N/8) ≥ (N/24)^3 and a single explicit size condition. -/

namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory
noncomputable section

private theorem log_primeCut (m : ℕ) :
    Real.log (primeCut m) = 4 * (m : ℝ) ^ 2 * Real.log 2 := by
  unfold primeCut
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  <;> ring

private theorem parameters_of_width {m h : ℕ} (hm : (1024 : ℝ) ≤ m)
    (hh : h ∈ widths m) (b : Bool) :
    BudgetParams m h b ((m : ℝ)^2) (2 * (m : ℝ)^2 / 3) (Real.log (primeCut m)) := by
  obtain ⟨_,_,hl,hu⟩ := Finset.mem_filter.mp hh
  have hlo : (4 : ℝ) * m ≤ (h : ℝ)^2 := by exact_mod_cast hl
  have hup : (4 : ℝ) * h ≤ m := by exact_mod_cast hu
  have hm0 : (0 : ℝ) < m := by linarith
  have hm2 : (1024 : ℝ) ≤ (m : ℝ)^2 := by nlinarith
  have ht : heatTime h = (h : ℝ)^2 / 4 + 1 / 8 := by
    unfold heatTime timeParam
    push_cast <;> rfl
  have hu2 := pow_le_pow_left₀ (by positivity) hup 2
  have hcen : center m h b = (m : ℝ) ^ 2 +
      (if b then (h : ℝ) / (2 * (m : ℝ)) else 0) := by
    cases b <;> simp [center, centerParam]
  have hrat : (h : ℝ) / (2 * (m : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hm2, by linarith, by linarith, ?_, ?_, rfl, ?_, ?_⟩
  · rw [hcen]
    apply le_add_of_nonneg_right
    split <;> positivity
  · rw [hcen]
    apply add_le_add le_rfl
    split
    · exact hrat
    · norm_num
  · rw [log_primeCut]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]
  · rw [log_primeCut]
    have hlog : Real.log 2 ≤ (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (m : ℝ))]

private theorem poly_exp_bound {A S N : ℝ} (hA : 0 < A) (hn : 1 ≤ N)
    (hsize : 24 ^ 3 * (8 + A * (72 + 2 * |S|)) ≤ N) :
    (6 + 2 * N + A * (64 * N ^ 2 + 8 * N + 2 * |S|)) * Real.exp (-(N / 8)) ≤ 1 := by
  have hn0 : 0 < N := by linarith
  have hsq : N ≤ N ^ 2 := by nlinarith
  have hc : 6 + 2 * N ≤ 8 * N ^ 2 := by linarith
  have hp : 64 * N ^ 2 + 8 * N + 2 * |S| ≤ (72 + 2 * |S|) * N ^ 2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_left (hn.trans hsq) (abs_nonneg S)]
  have he : N / 24 ≤ Real.exp (N / 24) := by linarith [Real.add_one_le_exp (N / 24)]
  have hcub := pow_le_pow_left₀ (by positivity) he 3
  have hex : Real.exp (N / 24) ^ 3 = Real.exp (N / 8) := by
    rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> ring
  rw [hex] at hcub
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  calc
    _ ≤ (8 + A * (72 + 2 * |S|)) * N ^ 2 := by
      linarith only [hc, mul_le_mul_of_nonneg_left hp hA.le]
    _ ≤ (N / 24) ^ 3 := by
      linarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg N)]
    _ ≤ _ := hcub

/-- The window begins at exp(2m²/3). The index is independent of the width and shift. -/
theorem gaussianBudget_proof : GaussianBudget := by
  intro A S hA
  let L : ℝ := 24 ^ 3 * (8 + A * (72 + 2 * |S|))
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1024 (max (2 * (40 : ℝ)^8) L))
  refine ⟨k, ?_⟩
  intro m hm h hh b
  let N := (m : ℝ)^2
  let a := 2 * N / 3
  let c := Real.log (primeCut m)
  have hbase := hk.trans (by exact_mod_cast hm : (k : ℝ) ≤ m)
  have hm' : (1024 : ℝ) ≤ m := (le_max_left _ _).trans hbase
  have hmN : (m : ℝ) ≤ N := by unfold N; nlinarith
  have hL : L ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hbase.trans hmN))
  have hcut : 2 * (40 : ℝ)^8 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbase.trans hmN))
  have p : BudgetParams m h b N a c := parameters_of_width hm' hh b
  have hp : (0 : ℝ) < primeCut m := by unfold primeCut; positivity
  have hX : Real.exp c = primeCut m := Real.exp_log hp
  have hT : (40 : ℝ)^8 ≤ Real.exp a := by
    linarith only [p.left, hcut, Real.add_one_le_exp a]
  have hTX : Real.exp a ≤ primeCut m := (Real.exp_le_exp.mpr p.ac).trans hX.le
  refine ⟨Real.exp a, hT, hTX, ?_⟩
  have he := poly_exp_bound (A := A) (S := S) (N := N) hA
    (by linarith [p.large]) hL
  have h₁ := budget_main p
  have h₂ := budget_boundary p
  have h₃ := budget_low p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]

end
end QQRHPrimeRootArithmetic.PartB
