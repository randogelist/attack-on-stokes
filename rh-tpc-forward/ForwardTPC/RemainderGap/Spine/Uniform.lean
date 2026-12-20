import ForwardTPC.RemainderGap.Spine.Progressions

/-!
# An optional pointwise input for the progression estimate

The statement is compatible with uniform_psiRow. No claim that RH supplies
this estimate for nonprincipal characters is used here.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

def UniformOddRows : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q : ℕ, 2 ≤ X → Odd q → q ≤ X →
    |psiRow X q - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * (Real.sqrt X * (1 + Real.log X)^2)

/-- In the range q ≤ X^(2/5), the factor X^(1/10) left after summing
square-root errors absorbs the four logarithms. -/
theorem fixedResidueBV_of_uniformOddRows (hl : UniformOddRows) :
    FixedResidueBV := by
  obtain ⟨C,hC,hrow⟩ := hl
  have hs := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    (hs.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨N,hN⟩ := exists_nat_gt Y
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hn hx
  have hx0 : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hb,hlog⟩ := hY (X : ℝ) (hN.le.trans (Nat.cast_le.mpr hn))
  change 1 ≤ Real.log X at hlog
  have hl0 := zero_lt_one.trans_le hlog
  change ‖Real.log X ^ (4 : ℝ)‖ ≤ 1 * ‖(X : ℝ) ^ (1 / 10 : ℝ)‖ at hb
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl0.le 4),
    one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  let A := (Finset.Icc 1 X).filter (fun q => q^5 ≤ X^2 ∧ Odd q)
  let M := C * (Real.sqrt X * (2 * Real.log X)^2)
  have hsq : (1 + Real.log X)^2 ≤ (2 * Real.log X)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hlog]) 2
  have hu : fixedResidueError X ≤ (X : ℝ) ^ (2/5 : ℝ) * M := by
    calc
      _ ≤ ∑ _q ∈ A, M := by
        unfold fixedResidueError
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hqX,_,ho⟩ := Finset.mem_filter.mp hq
        refine (hrow X q hx ho (Finset.mem_Icc.mp hqX).2).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
          (Real.sqrt_nonneg _)) hC.le
      _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (fixedResidue_card_le X) (by unfold M; positivity)
  apply (le_div_iff₀ (pow_pos hl0 2)).mpr
  calc
    _ ≤ ((X : ℝ) ^ (2/5 : ℝ) * M) * (Real.log X)^2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = 4*C * ((X : ℝ) ^ (2/5 : ℝ) * Real.sqrt X) * (Real.log X)^4 := by
      unfold M
      ring
    _ ≤ 4*C * ((X : ℝ) ^ (2/5 : ℝ) * Real.sqrt X) * (X : ℝ) ^ (1/10 : ℝ) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4*C * (X : ℝ) := by
      rw [mul_assoc (4*C), Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
        show (2/5 : ℝ) + 1/2 + 1/10 = 1 by norm_num, Real.rpow_one]

end AttackOnTPC.RHTPC
end
