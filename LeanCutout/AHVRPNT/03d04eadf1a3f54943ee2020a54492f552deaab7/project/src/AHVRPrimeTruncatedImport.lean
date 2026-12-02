import AHVRPrimitiveGRH
import AHVRPrimeWindowCount
import AHVRPrimeContinuation
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.PerronIntegralShiftPrimitiveLFunction
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedPerronPsi

/-! Perron truncation and the contour shift give a zero sum at a height between
the cutoff and the cutoff plus one. The AHVR reciprocal mass estimate applies
at this height and supplies the centered character estimate. -/

noncomputable section
open Set
open scoped BigOperators

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

private def openStripZeros (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ χ.LFunction ρ = 0}

omit [NeZero q] in
private theorem psiError_eq_perron_sum (χ : DirichletCharacter ℂ q) (x : ℝ) :
    psiError χ x = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
      (if q = 1 then (x : ℂ) else 0) := by
  classical
  have hsum : psiSum χ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) := by
    rw [psiSum, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
      Finset.sum_insert (by simp), twistCoeff_zero, zero_add]
    exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
  simp only [psiError, principalIndicator, hsum, ite_mul, one_mul, zero_mul]

set_option maxHeartbeats 1000000 in
/-- The sharp Perron formula and the zero count supplied by AHVR bound the
actual centered, unsmoothed character sum at every real cutoff greater than 1. -/
theorem rawCharacterEstimate_of_importedFormula (hAHVR : ArithmeticHilbertVectorResolvent)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) : RawCharacterEstimate χ := by
  classical
  have hline := primitiveGRH_of_arithmeticHilbertVectorResolvent hAHVR q χ hp
  obtain ⟨M, hM, hcount⟩ := reciprocalZeroBound_of_criticalLine χ hline
    (characterDyadicZeroCount_of_unitWindows χ hp)
  obtain ⟨R, hR, shift⟩ := GlobalTheory.PerronShift.perron_shift
  obtain ⟨P, hP, perron⟩ := GlobalTheory.PerronPsi.truncated_perron_psi
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖
  let S := ∑ᶠ ρ ∈ openStripZeros χ 1, m ρ
  let L := 2 + Real.log (q : ℝ) + |S|
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  have hlogq := Real.log_nonneg hq
  have hL : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg S]
  apply rawCharacterEstimate_of_large χ (L := L) (C := 2 * P + 6 * R + M) hL
  intro x hx2
  have hx : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx
  have hlogx := Real.log_nonneg hx.le
  let U := L + Real.log x
  let H := x ^ (1/2 : ℝ)
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hUU : U ≤ U^2 := by nlinarith [sq_nonneg (U - 1)]
  have hH : 1 ≤ H := Real.one_le_rpow hx.le (by norm_num)
  change ‖psiError χ x‖ ≤ (2 * P + 6 * R + M) * U^2 * H
  obtain ⟨T, hxT, hTx, hr⟩ := shift q χ hp x x hx2 le_rfl
  have hp' := perron q χ x T (hx2.trans hxT) (by linarith) hx2
  have hfin : (openStripZeros χ T).Finite := GlobalTheory.ExplicitRect.finite_zeros χ T
  have hbig : (openStripZeros χ (x+2)).Finite := GlobalTheory.ExplicitRect.finite_zeros χ (x+2)
  let D := {ρ : ℂ | CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ x+1}
  have hd : D.Finite := hbig.subset (by
    intro ρ hρ
    rcases hρ with ⟨⟨hv, h0, h1⟩, ht⟩
    exact ⟨h0, h1, by linarith, hv⟩)
  let Z := hfin.toFinset
  have hD : IsTruncatedLZeroSet χ (x+1) hd.toFinset := fun _ => hd.mem_toFinset
  have hzero (ρ : ℂ) (hρ : ρ ∈ Z) : CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ x+1 := by
    rcases hfin.mem_toFinset.mp hρ with ⟨h0, h1, ht, hv⟩
    exact ⟨⟨hv, h0, h1⟩, ht.le.trans hTx⟩
  have hsub : Z ⊆ hd.toFinset := by
    intro ρ hρ
    exact (hD ρ).mpr (hzero ρ hρ)
  have hmass : (∑ ρ ∈ Z, m ρ) ≤ M * U^2 := by
    have h₁ : (∑ ρ ∈ Z, m ρ) ≤ ∑ ρ ∈ hd.toFinset, m ρ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [m]; positivity)
    have hlog1 : Real.log (x+1) ≤ 1 + Real.log x := by
      have h := Real.log_le_log (by linarith : 0 < x+1) (by linarith : x+1 ≤ 2*x)
      rw [Real.log_mul (by norm_num) hx0.ne'] at h
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h₂ : (1 + Real.log (x+1))^2 ≤ U^2 := pow_le_pow_left₀
      (by linarith [Real.log_nonneg (by linarith : 1 ≤ x+1)])
      (by dsimp [U, L]; linarith [abs_nonneg S]) 2
    exact h₁.trans ((hcount (x+1) (by linarith) hd.toFinset hD).trans (mul_le_mul_of_nonneg_left h₂ hM))
  let V := ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((x : ℂ)^ρ / ρ)
  have hV : ‖V‖ ≤ H * (M * U^2) := by
    have hsum := norm_truncatedLZeroSum_le_of_re χ
      (fun ρ (hρ : ρ ∈ Z) => hline ρ (hzero ρ hρ).1) hx0
    exact (by simpa only [V, truncatedLZeroSum, mul_div_assoc, m] using hsum :
      ‖V‖ ≤ H * ∑ ρ ∈ Z, m ρ).trans (mul_le_mul_of_nonneg_left hmass (zero_le_one.trans hH))
  rw [finsum_mem_eq_finite_toFinset_sum _ (show
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ χ.LFunction ρ = 0}.Finite from hfin)] at hr
  change ‖_ - _ + V‖ ≤ R * (x * Real.log ((q : ℝ)*x*x)^2 / x + Real.log ((q : ℝ)*x) + S) at hr
  rw [mul_div_cancel_left₀ _ hx0.ne'] at hr
  have hlogqx : Real.log ((q : ℝ)*x) = Real.log (q : ℝ) + Real.log x := Real.log_mul hq0.ne' hx0.ne'
  have hlogqxx : Real.log ((q : ℝ)*x*x) = Real.log (q : ℝ) + Real.log x + Real.log x := by
    rw [Real.log_mul (mul_ne_zero hq0.ne' hx0.ne') hx0.ne', hlogqx]
  have hsq : Real.log ((q : ℝ)*x*x)^2 ≤ (2*U)^2 := by
    rw [hlogqxx]
    apply pow_le_pow_left₀ (by linarith)
    dsimp only [U, L]; linarith [abs_nonneg S]
  have hqx : Real.log ((q : ℝ)*x) ≤ U := by
    rw [hlogqx]; dsimp only [U, L]; linarith [abs_nonneg S]
  have hSU : S ≤ U := by dsimp only [U, L]; linarith [le_abs_self S]
  have hr' := hr.trans (show _ ≤ R * (6 * U^2) from mul_le_mul_of_nonneg_left
    (by nlinarith only [hsq, hqx, hSU, hUU]) hR.le)
  have he : x * Real.log x ^ 2 / T ≤ Real.log x ^ 2 := by
    rw [div_le_iff₀ (hx0.trans_le hxT)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hxT (sq_nonneg (Real.log x))
  have hlogU : Real.log x ≤ U := by dsimp [U]; linarith
  have hP' := hp'.trans (show _ ≤ P * (2 * U^2) from mul_le_mul_of_nonneg_left
    (by linarith only [he, pow_le_pow_left₀ hlogx hlogU 2, hlogU, hUU]) hP.le)
  have hcombine (a b c v : ℂ) : ‖a - b + v‖ ≤ ‖a - c‖ + ‖c - b + v‖ := by
    calc ‖a - b + v‖ = ‖(a - c) + (c - b + v)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hcenter : ‖psiError χ x + V‖ ≤ P * (2 * U^2) + R * (6 * U^2) := by
    rw [psiError_eq_perron_sum]
    exact (hcombine _ _ _ _).trans (add_le_add hP' hr')
  calc
    ‖psiError χ x‖ = ‖(psiError χ x + V) - V‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ P * (2 * U^2) + R * (6 * U^2) + H * (M * U^2) := add_le_add hcenter hV
    _ ≤ (P * (2 * U^2) + R * (6 * U^2)) * H + H * (M * U^2) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hH) le_rfl
    _ = (2 * P + 6 * R + M) * U^2 * H := by ring

end AHVR.PrimeReconstruction
