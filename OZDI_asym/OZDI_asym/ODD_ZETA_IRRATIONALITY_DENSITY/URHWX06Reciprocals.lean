import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Weights

/-!
# WX-06. Variation bounds for reciprocal probes

Both reciprocals have the form y^k / (c f(y) g(y)). On the tail the two
factors are at least one, and their values and derivatives are at most
4y in absolute value. A single quotient estimate covers both probes.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

private def ProbeFactor (f : ℝ → ℝ) (y : ℝ) : Prop :=
  1 ≤ f y ∧ f y ≤ 4 * y ∧ ∃ d : ℝ, HasDerivAt f d y ∧ |d| ≤ 4 * y

private theorem first_probe_factor {y : ℝ} (hy : 6 ≤ y) :
    ProbeFactor (fun z => z - Real.sin z) y := by
  obtain ⟨sl, su⟩ := abs_le.mp (Real.abs_sin_le_one y)
  obtain ⟨cl, cu⟩ := abs_le.mp (Real.abs_cos_le_one y)
  refine ⟨?_, ?_, 1 - Real.cos y, (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y), ?_⟩
  · linarith
  · linarith
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem second_probe_factor {y : ℝ} (hy : 6 ≤ y) :
    ProbeFactor (fun z => (2 + Real.cos z) * z - 3 * Real.sin z) y := by
  have hy0 : 0 ≤ y := by linarith
  obtain ⟨sl, su⟩ := abs_le.mp (Real.abs_sin_le_one y)
  obtain ⟨cl, cu⟩ := abs_le.mp (Real.abs_cos_le_one y)
  have syl := mul_le_mul_of_nonneg_right sl hy0
  have syu := mul_le_mul_of_nonneg_right su hy0
  have cyl := mul_le_mul_of_nonneg_right cl hy0
  have cyu := mul_le_mul_of_nonneg_right cu hy0
  refine ⟨?_, ?_, -Real.sin y * y + (2 + Real.cos y) - 3 * Real.cos y, ?_, ?_⟩
  · linarith
  · linarith
  · have hd := ((Real.hasDerivAt_cos y).const_add (2 : ℝ)).mul (hasDerivAt_id' y)
    convert hd.sub ((Real.hasDerivAt_sin y).const_mul (3 : ℝ)) using 1 <;> ring
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem quotient_estimate {y : ℝ} (hy : 6 ≤ y) {k : ℕ} (hk : k ≤ 7)
    {N : ℝ → ℝ} {a : ℝ} (hN : 1 ≤ N y) (hu : N y ≤ y ^ 6)
    (hd : HasDerivAt N a y) (ha : |a| ≤ y ^ 6) :
    ∃ d : ℝ, HasDerivAt (fun z => z ^ k / N z) d y ∧
      |y ^ k / N y| ≤ y ^ 16 ∧ |d| ≤ y ^ 16 := by
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hpos : 0 < N y := by linarith
  have hsq : 7 ≤ y ^ 2 :=
    le_trans (by norm_num : (7 : ℝ) ≤ 6 ^ 2) (pow_le_pow_left₀ (by norm_num) hy 2)
  have hk' : (k : ℝ) ≤ 7 := by exact_mod_cast hk
  have hpow : y ^ k ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by omega)
  have hp : (k : ℝ) * y ^ (k - 1) ≤ y ^ 8 := by
    calc
      _ ≤ y ^ 2 * y ^ 6 :=
        mul_le_mul (hk'.trans hsq) (pow_le_pow_right₀ hy1 (by omega))
          (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨((k : ℝ) * y ^ (k - 1) * N y - y ^ k * a) / (N y) ^ 2, ?_, ?_, ?_⟩
  · convert ((hasDerivAt_id' y).pow k).div hd hpos.ne' using 1 <;> ring
  · rw [abs_of_nonneg (by positivity : 0 ≤ y ^ k / N y)]
    exact (div_le_self (pow_nonneg hy0.le k) hN).trans (pow_le_pow_right₀ hy1 (by omega))
  · have hden : 1 ≤ (N y) ^ 2 := one_le_pow₀ hN
    rw [abs_div, abs_of_nonneg (sq_nonneg (N y))]
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * y ^ (k - 1) * N y),
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ k)]
    calc
      _ ≤ y ^ 8 * y ^ 6 + y ^ 8 * y ^ 6 :=
        add_le_add (mul_le_mul hp hu hpos.le (by positivity))
          (mul_le_mul hpow ha (abs_nonneg _) (by positivity))
      _ = 2 * y ^ 14 := by ring
      _ ≤ y ^ 2 * y ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

private theorem product_reciprocal {y : ℝ} (hy : 6 ≤ y) {k : ℕ} (hk : k ≤ 7)
    {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 32)
    {f g : ℝ → ℝ} (hf : ProbeFactor f y) (hg : ProbeFactor g y) :
    ∃ d : ℝ, HasDerivAt (fun z => (c * f z * g z / z ^ k)⁻¹) d y ∧
      |(c * f y * g y / y ^ k)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16 := by
  obtain ⟨fl, fu, a, fa, au⟩ := hf
  obtain ⟨gl, gu, b, gb, bu⟩ := hg
  have hy0 : 0 < y := by linarith
  have hc0 : 0 < c := by linarith
  have hf0 : 0 < f y := by linarith
  have hg0 : 0 < g y := by linarith
  have hm : 32 * (4 * y) * (4 * y) + 32 * (4 * y) * (4 * y) ≤ y ^ 6 := by
    have h4 : 1024 ≤ y ^ 4 :=
      le_trans (by norm_num : (1024 : ℝ) ≤ 6 ^ 4) (pow_le_pow_left₀ (by norm_num) hy 4)
    calc
      _ = 1024 * y ^ 2 := by ring
      _ ≤ y ^ 4 * y ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
      _ = _ := by ring
  have hd : HasDerivAt (fun z => c * f z * g z) (c * a * g y + c * f y * b) y := by
    convert (fa.const_mul c).mul gb using 1 <;> ring
  have flip (u v : ℝ) : (u / v)⁻¹ = v / u := by
    rw [div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
  simp only [flip]
  refine quotient_estimate hy hk (N := fun z => c * f z * g z) ?_ ?_ hd ?_
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc fl) gl
  · calc
      _ ≤ 32 * (4 * y) * (4 * y) := by gcongr <;> assumption
      _ ≤ _ := (le_add_of_nonneg_right (by positivity)).trans hm
  · refine (abs_add_le _ _).trans (le_trans ?_ hm)
    simp only [abs_mul, abs_of_pos hc0, abs_of_pos hf0, abs_of_pos hg0]
    gcongr <;> assumption

theorem probeEven_reciprocal (y : ℝ) (hy : 6 ≤ y) :
    ∃ d : ℝ, HasDerivAt (fun z => (probeEven z)⁻¹) d y ∧
      |(probeEven y)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16 := by
  simpa only [probeEven, pow_two, ← mul_assoc] using
    product_reciprocal hy (k := 6) (by norm_num) (c := 16) (by norm_num) (by norm_num)
      (first_probe_factor hy) (first_probe_factor hy)

theorem probeOdd_reciprocal (y : ℝ) (hy : 6 ≤ y) :
    ∃ d : ℝ, HasDerivAt (fun z => (probeOdd z)⁻¹) d y ∧
      |(probeOdd y)⁻¹| ≤ y ^ 16 ∧ |d| ≤ y ^ 16 :=
  product_reciprocal hy (k := 7) (by norm_num) (c := 32) (by norm_num) (by norm_num)
    (first_probe_factor hy) (second_probe_factor hy)

#print axioms probeEven_reciprocal
#print axioms probeOdd_reciprocal

end Secondgen.Admission.OddURH.WX06

end
