import ForwardTPC.Spine.Distribution

/-!
# A fixed-residue estimate at every cutoff implies MeanAP

The prime-power estimate follows RowLimit. Its extra shift and the modulus 1
are retained in the all-cutoff bound.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- The fifth-power cutoff contains at most X^(2/5) moduli. -/
theorem fixedResidue_card_le (X : ℕ) :
    (((Finset.Icc 1 X).filter (fun q => q^5 ≤ X^2 ∧ Odd q)).card : ℝ) ≤
      (X : ℝ) ^ (2/5 : ℝ) := by
  have hsub : (Finset.Icc 1 X).filter (fun q => q^5 ≤ X^2 ∧ Odd q) ⊆
      Finset.Icc 1 ⌊(X : ℝ) ^ (2/5 : ℝ)⌋₊ := by
    intro q hq
    obtain ⟨hqX,hpow,_⟩ := Finset.mem_filter.mp hq
    have hreal : (q : ℝ)^5 ≤ (X : ℝ)^2 := by exact_mod_cast hpow
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqX).1, Nat.le_floor ?_⟩
    calc
      (q : ℝ) = ((q : ℝ)^5) ^ (((5 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg q) (by decide : (5 : ℕ) ≠ 0)).symm
      _ ≤ ((X : ℝ)^2) ^ (((5 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hreal (by positivity)
      _ = (X : ℝ) ^ (2/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg X)]
        norm_num [div_eq_mul_inv]
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

private def bvRowTail (X : ℕ) : ℝ :=
  Real.log 2 + (Chebyshev.psi X - Chebyshev.theta X)

/-- The discarded mass is bounded by the prime 2 and all proper prime powers. -/
private theorem bv_row_psi_error (X d : ℕ) :
    |row X d - psiRow X d| ≤ bvRowTail X := by
  let A := (Finset.Ioc 0 X).filter (fun n => d ∣ n + 2)
  let P := (starts X).filter (fun p => d ∣ p + 2)
  let f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  have hf (n : ℕ) : 0 ≤ f n := ArithmeticFunction.vonMangoldt_nonneg
  have hrow : row X d = ∑ n ∈ P, f n := by
    unfold row
    refine Finset.sum_congr rfl fun n hn => ?_
    have hp : n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    exact (ArithmeticFunction.vonMangoldt_apply_prime hp).symm
  have hsub : P ⊆ A := by
    intro n hn
    simp only [P, starts, Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide : 0 < 3) hn.1.1.1, hn.1.1.2⟩, hn.2⟩
  have hlow : (∑ n ∈ P, f n) ≤ ∑ n ∈ A, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
  have hpr : A.filter Nat.Prime ⊆ insert 2 P := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases eq_or_ne n 2 with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    have hn2 := hn.2.two_le
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.1.1.2⟩, hn.2⟩, hn.1.2⟩))
  have htwo : 2 ∉ P := by simp [P, starts]
  have hprime : (∑ n ∈ A.filter Nat.Prime, f n) ≤ Real.log 2 + ∑ n ∈ P, f n := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hpr (fun n _ _ => hf n)
    have ht : f 2 = Real.log 2 := by
      simpa only [Nat.cast_two] using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    rwa [Finset.sum_insert htwo, ht] at hh
  have hproper : (∑ n ∈ A.filter (fun n => ¬n.Prime), f n) ≤
      Chebyshev.psi X - Chebyshev.theta X := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hf n)
    intro n hn
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hp⟩
  rw [hrow, abs_sub_comm]
  change |(∑ n ∈ A, f n) - ∑ n ∈ P, f n| ≤ bvRowTail X
  rw [abs_of_nonneg (sub_nonneg.mpr hlow), bvRowTail]
  linarith only [Finset.sum_filter_add_sum_filter_not A Nat.Prime f, hprime, hproper]

/-- For X ≥ 16 the shifted cube cutoff lies inside the BV range.
The shift by 2 is kept in the natural number inequality. -/
private theorem bv_smallModuli_subset {X : ℕ} (hX : 16 ≤ X) :
    smallModuli X ⊆ (Finset.Icc 1 X).filter (fun d => d^5 ≤ X^2 ∧ Odd d) := by
  intro d hd
  obtain ⟨hl, hc, ho⟩ := Finset.mem_filter.mp hd
  have hd1 := (Finset.mem_Icc.mp hl).1
  have hd5 : d^5 ≤ X^2 := by
    by_cases h4 : 4 ≤ d
    · have hp : 4 * d^5 ≤ 4 * X^2 := calc
        _ ≤ d * d^5 := Nat.mul_le_mul_right _ h4
        _ = (d^3)^2 := by ring
        _ ≤ (2 * X)^2 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
      omega
    · have hs : d^5 ≤ 3^5 := Nat.pow_le_pow_left (by omega) 5
      exact hs.trans ((by decide : (3:ℕ)^5 ≤ 16^2).trans (Nat.pow_le_pow_left hX 2))
  have hdX : d ≤ X := by
    by_contra! hgt
    have hu : d^2 ≤ d^5 := pow_le_pow_right₀ hd1 (by decide)
    have hsq := Nat.pow_le_pow_left (show X+1 ≤ d by omega) 2
    have hh := hsq.trans (hu.trans hd5)
    rw [show (X+1)^2 = X^2 + 2*X + 1 by ring] at hh
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1,hdX⟩,hd5,ho⟩

private theorem bv_meanError_le {X : ℕ} (hX : 16 ≤ X) :
    meanError X ≤ fixedResidueError X + (X:ℝ)^(2/5:ℝ) * bvRowTail X := by
  have htail : 0 ≤ bvRowTail X := (abs_nonneg _).trans (bv_row_psi_error X 1)
  have hsub := bv_smallModuli_subset hX
  have hc : ((smallModuli X).card : ℝ) ≤ (X:ℝ)^(2/5:ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (fixedResidue_card_le X)
  unfold meanError
  calc
    _ ≤ ∑ d ∈ smallModuli X,
        (|psiRow X d - (X:ℝ) / (Nat.totient d : ℝ)| + bvRowTail X) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [add_comm]
      exact (abs_sub_le _ (psiRow X d) _).trans
        (add_le_add (bv_row_psi_error X d) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold fixedResidueError
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => abs_nonneg _)) (mul_le_mul_of_nonneg_right hc htail)

/-- The total cost of discarding proper powers is O(X^(9/10) log X). -/
private theorem bv_rowTail_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Real.log X * ((X:ℝ)^(2/5:ℝ) * bvRowTail X) ≤ ε * (X:ℝ) := by
  obtain ⟨C, hC, hbig⟩ := Chebyshev.isBigO_psi_sub_theta_sqrt.exists_pos
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hbig.bound
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
      (by positivity : 0 < ε / (C + 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt (max Y Z)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with X hXN hX
  have hmax := hN.le.trans (Nat.cast_le.mpr hXN)
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp := zero_lt_one.trans_le hx
  have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hx
  have hb := hY X ((le_max_left Y Z).trans hmax)
  change ‖Chebyshev.psi X - Chebyshev.theta X‖ ≤ C * ‖Real.sqrt X‖ at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hb
  have ht : bvRowTail X ≤ (C+1) * Real.sqrt X := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold bvRowTail
    linarith only [h2,hs,(le_abs_self _).trans hb]
  have hlog := Real.log_nonneg hx
  have hl := hZ X ((le_max_right Y Z).trans hmax)
  change ‖Real.log X‖ ≤ ε / (C+1) * ‖(X:ℝ)^(1/10:ℝ)‖ at hl
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    div_mul_eq_mul_div] at hl
  have hfac := (le_div_iff₀ (by positivity : 0 < C+1)).mp hl
  calc
    _ ≤ Real.log X * ((X:ℝ)^(2/5:ℝ) * ((C+1) * Real.sqrt X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hlog
    _ = (Real.log X * (C+1)) * ((X:ℝ)^(2/5:ℝ) * Real.sqrt X) := by ring
    _ ≤ (ε * (X:ℝ)^(1/10:ℝ)) * ((X:ℝ)^(2/5:ℝ) * Real.sqrt X) :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ε * (X:ℝ) := by
      rw [mul_assoc ε, Real.sqrt_eq_rpow, ← Real.rpow_add hp, ← Real.rpow_add hp,
        show (1/10:ℝ) + (2/5 + 1/2) = 1 by norm_num, Real.rpow_one]

private theorem bv_fixed_small (hb : FixedResidueBV) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.log X * fixedResidueError X ≤ ε * (X:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := hb
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, ht.eventually (eventually_ge_atTop (C / ε))] with X hbX hratio
  change C / ε ≤ Real.log X at hratio
  have hp := (div_pos hC he).trans_le hratio
  have hc := (div_le_iff₀ he).mp hratio
  refine (mul_le_mul_of_nonneg_left hbX hp.le).trans ?_
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hp 2)).mpr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp.le)
    (Nat.cast_nonneg (α := ℝ) X)).trans_eq ?_
  ring

/-- Fixed-residue BV at all large cutoffs supplies the required mean
error over the odd shifted cube moduli, with the full log(X+2) factor. -/
theorem meanAP_of_fixedResidueBV (hb : FixedResidueBV) : MeanAP := by
  intro ε he
  have he4 : 0 < ε / 4 := by positivity
  filter_upwards [bv_fixed_small hb he4, bv_rowTail_small he4,
    eventually_ge_atTop (16:ℕ)] with X hfix htail hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hs : (X:ℝ) + 2 ≤ (X:ℝ)^2 := by
    exact_mod_cast (show X+2 ≤ X^2 by nlinarith)
  have hl := Real.log_le_log (by positivity : 0 < (X:ℝ) + 2) hs
  rw [Real.log_pow, Nat.cast_two] at hl
  have hn : 0 ≤ meanError X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (mul_le_mul_of_nonneg_right hl hn).trans ?_
  have h := mul_le_mul_of_nonneg_left (bv_meanError_le hX) (Real.log_nonneg hx)
  linarith only [h,hfix,htail]

end AttackOnTPC.RHTPC
end
