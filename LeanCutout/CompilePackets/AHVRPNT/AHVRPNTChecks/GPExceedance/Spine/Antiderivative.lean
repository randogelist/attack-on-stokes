import AHVRPNTChecks.GPExceedance.Spine.IntegralTail

/-! The finite polynomial in finitePole is the exact normalized logarithmic
integral, including both endpoints. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace AHVR.PrimeReconstruction.GPExceedance

private def polePoly (k : ℕ) (z u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k+1), u^j / (j.factorial : ℂ) / z^(k+1-j)

private lemma polePoly_zero (k : ℕ) (z : ℂ) : polePoly k z 0 = 1/z^(k+1) := by
  unfold polePoly
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
  · simp
  · intro j _ hj
    rw [zero_pow hj, zero_div, zero_div]

private lemma polePoly_succ (k : ℕ) (z u : ℂ) :
    polePoly (k+1) z u = (polePoly k z u + u^(k+1) / ((k+1).factorial : ℂ)) / z := by
  unfold polePoly
  rw [Finset.sum_range_succ, add_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k+1+1-j = k+1-j+1 by omega, pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [show k+1+1-(k+1) = 1 by omega, pow_one]

private lemma deriv_polePoly (k : ℕ) {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    HasDerivAt (polePoly k z) (z * polePoly k z u - u^k/(k.factorial : ℂ)) u := by
  induction k with
  | zero =>
    have hp : polePoly 0 z = fun _ => 1/z := by funext v; simp [polePoly]
    rw [hp]
    simpa [one_div, hz] using (hasDerivAt_const u (1/z))
  | succ k ih =>
    have hm : HasDerivAt (fun v : ℂ => v^(k+1) / ((k+1).factorial : ℂ))
        (u^k/(k.factorial : ℂ)) u := by
      have hd := ((hasDerivAt_id' u).fun_pow (k+1)).div_const ((k+1).factorial : ℂ)
      have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ hn] at hd
      simpa only [Nat.factorial_succ, Nat.cast_mul] using hd
    have hp : polePoly (k+1) z = fun v =>
        (polePoly k z v + v^(k+1)/((k+1).factorial : ℂ)) / z := funext (polePoly_succ k z)
    rw [hp]
    have hd := (ih.fun_add hm).div_const z
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hz] at hd
    rw [mul_div_cancel₀ _ hz, add_sub_cancel_right]
    exact hd

private def polePrim (k : ℕ) (s u : ℂ) : ℂ :=
  -Complex.exp ((1-s) * u) * polePoly k (s-1) u

private lemma deriv_polePrim (k : ℕ) {s : ℂ} (hs : s - 1 ≠ 0) (u : ℂ) :
    HasDerivAt (polePrim k s)
      (Complex.exp ((1-s) * u) * (u^k / (k.factorial : ℂ))) u := by
  have he := ((hasDerivAt_id' u).const_mul (1-s)).cexp
  have hd := he.fun_neg.fun_mul (deriv_polePoly k hs u)
  unfold polePrim
  convert hd using 1 <;> first | rfl | ring

private lemma deriv_polePrim_real (k : ℕ) {s : ℂ} (hs : s - 1 ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => polePrim k s (Real.log y))
      ((Real.log x : ℂ)^k / (x : ℂ)^s / (k.factorial : ℂ)) x := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : Complex.exp ((1-s) * (Real.log x : ℂ)) = (x : ℂ) / (x : ℂ)^s := by
    rw [sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hx,
      Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx.le, mul_comm s]
  have hd := (deriv_polePrim k hs (Real.log x)).comp x (Real.hasDerivAt_log hx.ne').ofReal_comp
  rw [he, Complex.ofReal_inv] at hd
  have hcancel (v d : ℂ) :
      (x : ℂ) / (x : ℂ)^s * (v / d) * (x : ℂ)⁻¹ = v / (x : ℂ)^s / d := by
    calc
      _ = (v / (x : ℂ)^s / d) * ((x : ℂ) * (x : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hxc, mul_one]
  rw [hcancel] at hd
  exact hd

theorem finitePole_eq_integral (k : ℕ) (t : ℝ) :
    finitePole k t =
      (∫ x : ℝ in (1 : ℝ)..((10 : ℝ)^(k+1)), (Real.log x : ℂ)^k / (x : ℂ)^(center t)) /
        (k.factorial : ℂ) := by
  have hs : center t - 1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    norm_num [center] at e
  have hs0 : center t ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    norm_num [center] at e
  have hpos (x : ℝ) (hx : x ∈ uIcc (1 : ℝ) ((10 : ℝ)^(k+1))) : 0 < x := by
    rw [uIcc_of_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))] at hx
    exact zero_lt_one.trans_le hx.1
  have hc : ContinuousOn
      (fun x : ℝ => (Real.log x : ℂ)^k / (x : ℂ)^(center t) / (k.factorial : ℂ))
      (uIcc 1 ((10 : ℝ)^(k+1))) := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    exact (((((Real.hasDerivAt_log hx0).ofReal_comp.continuousAt).pow k).div
      (hasDerivAt_ofReal_cpow_const hx0 hs0).continuousAt
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hxc))).div_const _).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => deriv_polePrim_real k hs (hpos x hx)) hc.intervalIntegrable
  rw [intervalIntegral.integral_div] at hi
  rw [hi]
  simp only [polePrim, Real.log_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, polePoly_zero, neg_mul, one_mul]
  unfold finitePole poleTerm polePoly
  ring

end AHVR.PrimeReconstruction.GPExceedance
