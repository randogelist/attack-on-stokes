import AHVRPrimeDyadicCount
import AHVRPrimeContinuation
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.TruncatedExplicitFormula

/-! Apply the sharp primitive-character Perron formula at height equal to the
cutoff. Its zero sum excludes the boundary; monotonicity compares its absolute
mass with the closed-height count furnished by AHVR. -/

noncomputable section
open Set
open scoped BigOperators
open Formalism.MainNotions.GlobalTheoryTheory

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

private def openStripZeros (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T ∧ χ.LFunction ρ = 0}

private theorem imported_psi0_eq (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (x : ℝ) :
    psi0 χ x = psiError χ x := by
  classical
  have hiff : χ = 1 ↔ q = 1 := by
    constructor
    · intro h
      have hc : χ.conductor = q := hp
      rw [h, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    · rintro rfl
      exact DirichletCharacter.level_one χ
  have hcut : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hz : 0 ∉ Finset.Icc 1 ⌊x⌋₊ := by simp
  have hsum : psiSum χ x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) := by
    rw [psiSum, hcut, Finset.sum_insert hz, twistCoeff_zero, zero_add]
    exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
  unfold psi0 psiError principalIndicator
  rw [hsum]
  by_cases he : q = 1
  · simp only [if_pos he, if_pos (hiff.mpr he), one_mul]
  · simp only [if_neg he, if_neg (fun h => he (hiff.mp h)), zero_mul]

private theorem small_psi (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) (hx2 : x < 2) :
    ‖psiError χ x‖ ≤ 2 := by
  have hx0 := zero_lt_one.trans hx
  have hn : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff hx0.le).mpr (by
    simpa only [Nat.cast_one, one_add_one_eq_two] using And.intro hx.le hx2)
  have hsum : psiSum χ x = 0 := by
    unfold psiSum
    rw [hn]
    apply Finset.sum_eq_zero
    intro n hn'
    have h := (Finset.mem_Icc.mp hn').2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      simp [twistCoeff, ArithmeticFunction.vonMangoldt_apply_one]
  by_cases he : q = 1
  · simpa [psiError, hsum, principalIndicator, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0] using hx2.le
  · simp [psiError, hsum, principalIndicator, he]

set_option maxHeartbeats 1000000 in
/-- The sharp Perron formula and the zero count supplied by AHVR bound the
actual centered, unsmoothed character sum at every real cutoff greater than 1. -/
theorem rawCharacterEstimate_of_importedFormula (hAHVR : ArithmeticHilbertVectorResolvent)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) : RawCharacterEstimate χ := by
  classical
  have hGRH := textbookGRH_of_arithmeticHilbertVectorResolvent hAHVR
  obtain ⟨M, hM, hcount⟩ := reciprocalZeroBound_of_dyadicCount hGRH χ
    (characterDyadicZeroCount_of_ahvr hAHVR χ hp)
  obtain ⟨R, hR, formula⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  let m := fun ρ : ℂ => (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖
  let S := ∑ᶠ ρ ∈ openStripZeros χ 1, m ρ
  let L := 1 + Real.log (q : ℝ) + |S|
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq
  have hlogq := Real.log_nonneg hq
  have hL : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg S]
  let C := 6 * R + M + 2
  have hC : 0 ≤ C := by dsimp [C]; linarith
  refine ⟨L, C, zero_le_one.trans hL, hC, ?_⟩
  intro x hx
  change 1 < x at hx
  have hx0 := zero_lt_one.trans hx
  have hlogx := Real.log_nonneg hx.le
  let U := L + Real.log x
  let H := x ^ (1/2 : ℝ)
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hU2 : 1 ≤ U^2 := by nlinarith [sq_nonneg (U - 1)]
  have hUU : U ≤ U^2 := by nlinarith [sq_nonneg (U - 1)]
  have hH : 1 ≤ H := Real.one_le_rpow hx.le (by norm_num)
  change ‖psiError χ x‖ ≤ C * U^2 * H
  by_cases hx2 : 2 ≤ x
  · obtain ⟨hfin, hr⟩ := formula q χ hp x x hx2 le_rfl
    have hbig : (openStripZeros χ (x+1)).Finite :=
      (formula q χ hp (x+1) (x+1) (by linarith) le_rfl).1
    let D := {ρ : ℂ | CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ x}
    have hd : D.Finite := hbig.subset (by
      intro ρ hρ
      rcases hρ with ⟨⟨hv, h0, h1⟩, ht⟩
      exact ⟨h0, h1, by linarith, hv⟩)
    let Z := hfin.toFinset
    have hD : IsTruncatedLZeroSet χ x hd.toFinset := fun _ => hd.mem_toFinset
    have hzero (ρ : ℂ) (hρ : ρ ∈ Z) : CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ x := by
      rcases hfin.mem_toFinset.mp hρ with ⟨h0, h1, ht, hv⟩
      exact ⟨⟨hv, h0, h1⟩, ht.le⟩
    have hsub : Z ⊆ hd.toFinset := by
      intro ρ hρ
      exact (hD ρ).mpr (hzero ρ hρ)
    have hmass : (∑ ρ ∈ Z, m ρ) ≤ M * U^2 := by
      have h₁ : (∑ ρ ∈ Z, m ρ) ≤ ∑ ρ ∈ hd.toFinset, m ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [m]; positivity)
      have h₂ : (1 + Real.log x)^2 ≤ U^2 := pow_le_pow_left₀ (by linarith)
        (show 1 + Real.log x ≤ U by dsimp [U]; linarith) 2
      exact h₁.trans ((hcount x hx2 hd.toFinset hD).trans (mul_le_mul_of_nonneg_left h₂ hM))
    let V := ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * ((x : ℂ)^ρ / ρ)
    have hV : ‖V‖ ≤ H * (M * U^2) := by
      calc
        ‖V‖ ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt χ.LFunction ρ : ℂ) * ((x : ℂ)^ρ / ρ)‖ := norm_sum_le _ _
        _ = H * ∑ ρ ∈ Z, m ρ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ hρ
          have hline := hGRH q χ ρ (hzero ρ hρ).1
          rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hline]
          dsimp only [m, H]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmass (zero_le_one.trans hH)
    rw [imported_psi0_eq χ hp, finsum_mem_eq_finite_toFinset_sum _ hfin] at hr
    change ‖psiError χ x + V‖ ≤ R * (x * Real.log ((q : ℝ)*x*x)^2 / x + Real.log ((q : ℝ)*x) + S) at hr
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
    have hr' : ‖psiError χ x + V‖ ≤ R * (6 * U^2) := hr.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hsq, hqx, hSU, hUU]) hR.le)
    calc
      ‖psiError χ x‖ = ‖(psiError χ x + V) - V‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ R * (6 * U^2) + H * (M * U^2) := add_le_add hr' hV
      _ ≤ R * (6 * U^2) * H + H * (M * U^2) :=
        add_le_add (le_mul_of_one_le_right (by positivity) hH) le_rfl
      _ = (6 * R + M) * U^2 * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 6 * R + M ≤ C by dsimp [C]; linarith) (sq_nonneg U)) (zero_le_one.trans hH)
  · calc
      ‖psiError χ x‖ ≤ 2 := small_psi χ hx (lt_of_not_ge hx2)
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ C * U^2 := le_mul_of_one_le_right hC hU2
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC (sq_nonneg U)) hH

end AHVR.PrimeReconstruction
