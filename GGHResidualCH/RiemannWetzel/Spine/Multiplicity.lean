import RiemannWetzel.Spine.Tail

/-!
# BX05. Multiplicity and finite counts of the displaced product

Repeated ordinates are allowed. A factor contributes one to the order at
its upper root. Interchanging the sum over distinct zeros and the sum over
factor indices then counts occurrences, including the endpoint of the band.
-/

noncomputable section
namespace RiemannWetzel.Spectrum
open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {D : Spectrum} {b : Config}

def upperRoot (b : Config) (i : ℕ) : ℂ :=
  half + (Real.sqrt (b i) : ℂ) * Complex.I

theorem upperRoot_im (b : Config) (i : ℕ) :
    (upperRoot b i).im = Real.sqrt (b i) := by
  simp [upperRoot, half]

theorem upperRoot_sq (hb : D.Box b) (i : ℕ) :
    (upperRoot b i - half)^2 = -(b i : ℂ) := by
  have hp := (D.a_pos i).trans_le (hb i).1
  simp only [upperRoot, add_sub_cancel_left, mul_pow, Complex.I_sq,
    ← Complex.ofReal_pow, Real.sq_sqrt hp.le, mul_neg_one]

theorem upperRoot_zero (hb : D.Box b) (i : ℕ) : D.curve b (upperRoot b i) = 0 := by
  apply (D.bx04_zero hb _).mpr
  exact ⟨i, by rw [upperRoot_sq hb i, neg_add_cancel]⟩

theorem factor_zero_upper_iff (hb : D.Box b) {z : ℂ} (hz : 0 < z.im) (i : ℕ) :
    D.factor b z i = 0 ↔ z = upperRoot b i := by
  have hp := (D.a_pos i).trans_le (hb i).1
  have hd : (D.den i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.den_pos i).ne'
  constructor
  · intro h
    have hnum : (z - half)^2 + (b i : ℂ) = 0 := by
      by_contra hn
      exact div_ne_zero hn hd h
    have he : (z - upperRoot b i) * ((z - half) + (upperRoot b i - half)) = 0 := by
      linear_combination hnum - upperRoot_sq hb i
    have hn : (z - half) + (upperRoot b i - half) ≠ 0 := by
      intro heq
      have him := congrArg Complex.im heq
      have hh : half.im = 0 := by simp [half]
      rw [Complex.add_im, Complex.sub_im, Complex.sub_im, upperRoot_im, hh,
        Complex.zero_im] at him
      linarith [Real.sqrt_pos.mpr hp]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  · rintro rfl
    rw [factor, upperRoot_sq hb i, neg_add_cancel, zero_div]

theorem factor_hasDerivAt (D : Spectrum) (b : Config) (i : ℕ) (z : ℂ) :
    HasDerivAt (fun w => D.factor b w i) (2 * (z - half) / (D.den i : ℂ)) z := by
  simpa [factor] using
    ((((hasDerivAt_id' z).sub_const half).pow 2).add_const (b i : ℂ)).div_const
      (D.den i : ℂ)

theorem factor_analyticAt (D : Spectrum) (b : Config) (i : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w => D.factor b w i) z := by
  have hf : Differentiable ℂ (fun w => D.factor b w i) :=
    fun w => (D.factor_hasDerivAt b i w).differentiableAt
  exact Complex.analyticOnNhd_univ_iff_differentiable.mpr hf z (mem_univ z)

/-- In the upper half-plane the derivative of every quadratic factor is nonzero. -/
theorem factor_order_upper (hb : D.Box b) {z : ℂ} (hz : 0 < z.im) (i : ℕ) :
    analyticOrderAt (fun w => D.factor b w i) z =
      (↑(if z = upperRoot b i then (1 : ℕ) else 0) : ℕ∞) := by
  have ha := D.factor_analyticAt b i z
  by_cases he : z = upperRoot b i
  · rw [if_pos he, ENat.natCast_one]
    refine ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      ((factor_zero_upper_iff hb hz i).mpr he) ?_
    rw [(D.factor_hasDerivAt b i z).deriv]
    have hne : z ≠ half := by
      intro h
      rw [h] at hz
      simp [half] at hz
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
      (Complex.ofReal_ne_zero.mpr (D.den_pos i).ne')
  · rw [if_neg he, ENat.natCast_zero]
    exact ha.analyticOrderAt_eq_zero.mpr (mt (factor_zero_upper_iff hb hz i).mp he)

private theorem prefix_order_upper (hb : D.Box b) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    AnalyticAt ℂ (fun w => ∏ i ∈ Finset.range k, D.factor b w i) z ∧
    analyticOrderAt (fun w => ∏ i ∈ Finset.range k, D.factor b w i) z =
      (↑(∑ i ∈ Finset.range k, if z = upperRoot b i then (1 : ℕ) else 0) : ℕ∞) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_empty, ENat.natCast_zero]
    exact ⟨analyticAt_const, analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)⟩
  | succ k ih =>
    have he : (fun w => ∏ i ∈ Finset.range (k+1), D.factor b w i) =
        (fun w => ∏ i ∈ Finset.range k, D.factor b w i) *
          (fun w => D.factor b w k) := by
      funext w
      simp only [Pi.mul_apply, Finset.prod_range_succ]
    have ha := D.factor_analyticAt b k z
    rw [he]
    refine ⟨ih.1.mul ha, ?_⟩
    rw [analyticOrderAt_mul ih.1 ha, ih.2, factor_order_upper hb hz k,
      Finset.sum_range_succ, ENat.natCast_add]

/-- The finite order is established before applying `ENat.toNat`. -/
theorem curve_order_in_band (hb : D.Box b) {T : ℝ} {k : ℕ} (ht : T < D.g k)
    {z : ℂ} (hz : 0 < z.im) (hzT : z.im ≤ T) :
    analyticOrderNatAt (D.curve b) z =
      ∑ i ∈ Finset.range k, if z = upperRoot b i then (1 : ℕ) else 0 := by
  obtain ⟨A, hA, hn, he⟩ := split_prefix hb ht
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hA z (mem_univ z)
  obtain ⟨hp, ho⟩ := prefix_order_upper hb hz k
  have he' : D.curve b = A * (fun w => ∏ i ∈ Finset.range k, D.factor b w i) := he
  rw [analyticOrderNatAt, he', analyticOrderAt_mul ha hp,
    ha.analyticOrderAt_eq_zero.mpr (hn z hz hzT), zero_add, ho, ENat.toNat_natCast]

/-- The upper-band count equals the inclusive squared-height prefix count. -/
theorem curve_reads {D : Spectrum} {b : Config} (hb : D.Box b) : D.Reads (D.curve b) b := by
  intro T k hT ht
  let Z := (D.bx04_bands hb T).toFinset
  have hm (z : ℂ) : z ∈ Z ↔ z ∈ upperBand (D.curve b) T :=
    (D.bx04_bands hb T).mem_toFinset
  have hroot (i : ℕ) : upperRoot b i ∈ Z ↔ b i ≤ T^2 := by
    rw [hm]
    change (D.curve b (upperRoot b i) = 0 ∧ 0 < (upperRoot b i).im ∧
      (upperRoot b i).im ≤ T) ↔ _
    rw [upperRoot_im]
    exact ⟨fun h => (Real.sqrt_le_iff.mp h.2.2).2, fun h =>
      ⟨upperRoot_zero hb i, Real.sqrt_pos.mpr ((D.a_pos i).trans_le (hb i).1),
        Real.sqrt_le_iff.mpr ⟨hT.le, h⟩⟩⟩
  unfold count
  rw [dif_pos (D.bx04_bands hb T)]
  calc
    _ = ∑ z ∈ Z, ∑ i ∈ Finset.range k, if z = upperRoot b i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro z hz
      have hh := (hm z).mp hz
      exact curve_order_in_band hb ht hh.2.1 hh.2.2
    _ = ∑ i ∈ Finset.range k, ∑ z ∈ Z, if z = upperRoot b i then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = prefixCount b T k := by
      unfold prefixCount
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : upperRoot b i ∈ Z
      · rw [if_pos ((hroot i).mp hi)]
        rw [Finset.sum_eq_single_of_mem (upperRoot b i) hi]
        · exact if_pos rfl
        · exact fun _ _ hne => if_neg hne
      · rw [if_neg (mt (hroot i).mpr hi)]
        refine Finset.sum_eq_zero ?_
        intro z hz
        have hne : z ≠ upperRoot b i := by
          intro heq
          rw [heq] at hz
          exact hi hz
        exact if_neg hne

end RiemannWetzel.Spectrum
end
