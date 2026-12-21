import QQRH_PartB.main
import RHMaster.QQRHClosure

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Part B. The derivative is nonnegative all the way to the lower cutoff.
Its integral is a boundary difference. No second Gaussian tail is needed. -/
namespace QQRHPrimeRootArithmetic.PartB.Compact
open MeasureTheory
noncomputable section

theorem lowTail {m h : ℕ} {b : Bool} {N a c : ℝ} (p : BudgetParams m h b N a c) :
    (∫ x in (1 : ℝ)..Real.exp a, |deriv (gaussWeight m h b) x| * (Real.log 4 * x)) ≤
      2 * Real.exp (-(N / 8)) := by
  let f := gaussWeight m h b
  let T := Real.exp a
  have ht := p.tpos
  have hT : 1 ≤ T := (le_add_of_nonneg_left p.apos.le).trans (Real.add_one_le_exp a)
  have incl : Set.uIcc 1 T ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hT]
    exact fun _ hx => zero_lt_one.trans_le hx.1
  have hc : ContinuousOn (deriv f) (Set.uIcc 1 T) :=
    (gaussWeight_deriv_continuous m h b).mono incl
  have hd : (∫ x in (1 : ℝ)..T, deriv f x) = f T - f 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := deriv f)
      ?_ hc.intervalIntegrable
    intro x hx
    exact ((gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))).hasDerivAt

  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : f T * T ≤ Real.exp (-(N/8)) :=
    (le_abs_self _).trans (p.boundary_tail (v := a) (Or.inl le_rfl))
  calc
    _ ≤ ∫ x in (1 : ℝ)..T, (2 * T) * deriv f x := by
      have hleft : ContinuousOn (fun x => |deriv f x| * (Real.log 4 * x)) (Set.uIcc 1 T) :=
        hc.abs.mul (continuousOn_const.mul continuousOn_id)
      have hright : ContinuousOn (fun x => (2 * T) * deriv f x) (Set.uIcc 1 T) :=
        continuousOn_const.mul hc
      refine intervalIntegral.integral_mono_on hT hleft.intervalIntegrable
        hright.intervalIntegrable ?_
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      have hl : Real.log x ≤ a := (Real.log_le_iff_le_exp hx0).mpr hx.2
      have hdrift : scoreDrift m h b (Real.log x) ≤ -(1/2) := by
        unfold scoreDrift
        rw [div_le_iff₀ (by positivity)]
        linarith only [hl, p.left, p.ylo, p.thi, p.large]
      have hpos : 0 ≤ scoreSlope m h b (Real.log x) := by
        unfold scoreSlope
        exact mul_nonneg (by linarith only [hdrift]) (by unfold scoreBell; positivity)
      have hd' := gaussWeight_deriv_exp m h b (Real.log x)
      rw [Real.exp_log hx0] at hd'
      have hn : 0 ≤ deriv f x := by
        apply le_of_mul_le_mul_left _ hx0
        rw [mul_zero]
        change 0 ≤ x * deriv (gaussWeight m h b) x
        rw [hd']
        exact mul_nonneg (Real.exp_pos _).le hpos
      change |deriv f x| * (Real.log 4 * x) ≤ (2 * T) * deriv f x
      rw [abs_of_nonneg hn, mul_comm (deriv f x)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h4 hx.2 hx0.le (by norm_num)) hn
    _ = 2 * (f T * T - f 1 * T) := by
      rw [intervalIntegral.integral_const_mul, hd]
      ring
    _ ≤ _ := by
      have hf : 0 ≤ f 1 * T := by unfold f gaussWeight T; positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hf).trans he) (by norm_num)


/- The cutoff parameters and the cubic estimate follow Part B's Budget.lean.
   The low endpoint now costs 2 exp(-N/8) throughout the window. -/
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
    (8 + A * (64 * N ^ 2 + 8 * N + 2 * |S|)) * Real.exp (-(N / 8)) ≤ 1 := by
  have hn0 : 0 < N := zero_lt_one.trans_le hn
  have hsq : N ≤ N ^ 2 := by nlinarith
  have hc : 8 ≤ 8 * N ^ 2 := by linarith only [hn, hsq]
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
theorem budget : GaussianBudget := by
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
  have h₃ := lowTail p
  have h₄ := budget_high (A := A) (S := S) p hA
  rw [hX] at h₁ h₂ h₄
  simp only [gaussianBudget]
  linarith only [he, h₁, h₂, h₃, h₄]


end
end QQRHPrimeRootArithmetic.PartB.Compact

namespace QQRHPrimeRootArithmetic.Compact

/-- Only right-strip points need a witness slope. The first premise is
    redundant in this direction, just as in the original Part A. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) := by
  intro _ slopes
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs h₁
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hs.ne')
  obtain ⟨m, hm, hw⟩ := slopes ((|s.im| + 1) / |s.re - 1 / 2|)
    (div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) hd)
  have h₀ : 0 < s.re := (half_pos (show (0 : ℝ) < 1 from one_pos)).trans hs
  exact hw s h₀ h₁ ((lt_add_of_pos_right _ one_pos).trans_le ((div_le_iff₀ hd).mp hm))

theorem cofinal : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all (RHMaster.allSlopeQQRH_of_rh PartB.reflectCap)

/-- Reassemble the same score, jumps, equivalence and arithmetic witness. -/
theorem partB : CX_this PartB.score :=
  PartB.partB_of_budget PartB.Compact.budget

theorem partAB : _root_.RiemannHypothesis :=
  partA PartB.score partB cofinal

theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, partB, cofinal, partAB⟩

end QQRHPrimeRootArithmetic.Compact

#check QQRHPrimeRootArithmetic.PartB.Compact.lowTail
#check QQRHPrimeRootArithmetic.Compact.partA
#check QQRHPrimeRootArithmetic.Compact.partB
#check QQRHPrimeRootArithmetic.Compact.partAB
#check QQRHPrimeRootArithmetic.Compact.unified
#print axioms QQRHPrimeRootArithmetic.Compact.unified
