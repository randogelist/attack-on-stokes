import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DifferenceSolve
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailError

/-!
For m = k+1 put N = 3m. Solve the difference equation for the leading
terms of the harmonic tail after clearing denominators. The polynomial
A approximates D p^N times this tail. The actual multiplier contains the
additional factor 1−1/p, so the final polynomial is A − A.divX.
-/

noncomputable section
namespace BKQ
open Filter Polynomial
open scoped Topology

private theorem eval_shift_eq (k : ℕ) (A E : Polynomial ℤ) (D p : ℕ)
    (he : C (D : ℤ) * (X^k * (X+1)^(3*(k+1))) =
      shiftNumerator (3*(k+1)) A + E) :
    (D : ℝ) * ((p : ℝ)^k * ((p : ℝ)+1)^(3*(k+1))) =
      polyValue A p * ((p : ℝ)+1)^(3*(k+1)) -
      polyValue A (p+1) * (p : ℝ)^(3*(k+1)) + polyValue E p := by
  have h := congrArg (fun R : Polynomial ℤ => polyValue R p) he
  simpa only [shiftNumerator, polyValue, eval_add, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X, eval_one, eval_comp, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_pow, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one] using h

private theorem divide_shift_eq (k : ℕ) {x : ℝ} (hx : 0 < x)
    (d a b e : ℝ)
    (he : d * (x^k * (x+1)^(3*(k+1))) =
      a * (x+1)^(3*(k+1)) - b * x^(3*(k+1)) + e) :
    d * (1 / x^oddOrder k) - (a / x^(3*(k+1)) - b / (x+1)^(3*(k+1))) =
      e / (x^(3*(k+1)) * (x+1)^(3*(k+1))) := by
  have hscale : d * (1 / x^oddOrder k) = d * x^k / x^(3*(k+1)) := by
    rw [show 3*(k+1) = oddOrder k + k by unfold oddOrder; omega, pow_add]
    field_simp
  rw [hscale]
  have hx' : 0 < x + 1 := by positivity
  field_simp
  linear_combination he

/-- The cleared polynomial relation gives a vanishing error even after
multiplication by p^(3m). The sign corresponds to the tail starting at p. -/
theorem harmonic_scaled (k : ℕ) (A E : Polynomial ℤ) (D : ℕ)
    (ha : A.natDegree ≤ k+1) (herr : E.natDegree ≤ 3*(k+1)-2)
    (he : C (D : ℤ) * (X^k * (X+1)^(3*(k+1))) =
      shiftNumerator (3*(k+1)) A + E) :
    Tendsto (fun p : ℕ => (p : ℝ)^(3*(k+1)) *
      ((D : ℝ) * harmonicTail k p - polyValue A p / (p : ℝ)^(3*(k+1)))) atTop (𝓝 0) := by
  let F (p : ℕ) :=
    (D : ℝ) * harmonicTail k p - polyValue A p / (p : ℝ)^(3*(k+1))
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_zero, sub_zero] using
      ((harmonicTail_zero k).const_mul (D : ℝ)).sub
        (polyValue_div_pow_zero A (3*(k+1)) (by omega))
  apply scaled_error_zero (3*(k+1)) (by omega) E herr F hF
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  unfold F
  rw [Nat.cast_add, Nat.cast_one, sub_sub_sub_comm, ← mul_sub, harmonicTail_step]
  exact divide_shift_eq k hp0 _ _ _ _ (eval_shift_eq k A E D p he)

private theorem divX_evaluation (A : Polynomial ℤ) (p : ℕ) :
    polyValue A p = polyValue A.divX p * (p : ℝ) + ((A.coeff 0 : ℤ) : ℝ) := by
  have he := congrArg (fun R : Polynomial ℤ => polyValue R p) (divX_mul_X_add A).symm
  simpa only [polyValue, eval_add, eval_mul, eval_X, eval_C, Int.cast_add,
    Int.cast_mul, Int.cast_natCast] using he

private theorem correct_multiplier (k p D : ℕ) (hp : 1 ≤ p) (hd : 0 < D)
    (A : Polynomial ℤ) :
    ((1 - 1 / (p : ℝ)) * ((p : ℝ)^(3*(k+1)) *
      ((D : ℝ) * harmonicTail k p - polyValue A p / (p : ℝ)^(3*(k+1)))) -
      ((A.coeff 0 : ℤ) : ℝ) / (p : ℝ)) / (D : ℝ) =
    polyValue (multiplier k) p * harmonicTail k p -
      polyValue (A - A.divX) p / (D : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hd0 : 0 < (D : ℝ) := by exact_mod_cast hd
  have hm : polyValue (multiplier k) p =
      (p : ℝ)^(3*(k+1)-1) * ((p : ℝ)-1) := by simp [multiplier, polyValue]
  have hs : polyValue (A - A.divX) p = polyValue A p - polyValue A.divX p := by
    simp only [polyValue, eval_sub, Int.cast_sub]
  have hpow : (p : ℝ)^(3*(k+1)) = (p : ℝ)^(3*(k+1)-1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 3*(k+1))]
  rw [hm, hs, divX_evaluation A p, mul_sub ((p : ℝ)^(3*(k+1))) _ _,
    mul_div_cancel₀ _ (pow_pos hp0 _).ne', hpow]
  field_simp <;> ring

/-- Integer coefficients, positive common denominator and degree bound
for every odd order, including m = 1. -/
theorem tailExpansion : TailExpansion := by
  intro k
  obtain ⟨A, E, D, hd, ha, herr, he⟩ := harmonic_polynomials (k+1) (by omega)
  have hs := harmonic_scaled k A E D ha herr he
  refine ⟨A - A.divX, D, hd, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le ha ((natDegree_divX_le (p := A)).trans ha))
  · have hfactor : Tendsto (fun p : ℕ => 1 - 1 / (p : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have ht := ((hfactor.mul hs).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((A.coeff 0 : ℤ) : ℝ))).div_const (D : ℝ)
    rw [mul_zero, sub_zero, zero_div] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
    exact correct_multiplier k p D hp hd A

end BKQ
end
