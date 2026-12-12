import KTheta6N.Spine.KTArchEnergy
import KTheta6N.Spine.KTArchFieldPrimitive

section CompactField

open Real Finset MeasureTheory

namespace KTheta.Stage3.Arch

/-- The real external field of the compact `(8,1,5,6)` family, in
integral form rather than as a floating-point surrogate. -/
noncomputable def compactField (t : ℝ) : ℝ :=
  5 * (∫ u in (0:ℝ)..(1/8), Real.log (t^2+u^2)) -
    (∫ u in (0:ℝ)..1, Real.log (t^2+u^2)) - 2*Real.pi*t

noncomputable def compactJ (c t : ℝ) : ℝ :=
  c*Real.log (t^2+c^2) - 2*c + 2*t*Real.arctan (c/t)

/-- The exact elementary field used by the rational interval replay. -/
theorem compactField_eq {t : ℝ} (ht : 0 < t) :
    compactField t = 5*compactJ (1/8) t - compactJ 1 t - 2*Real.pi*t := by
  unfold compactField compactJ
  rw [integral_log_add_sq (sq_pos_of_pos ht),
    integral_log_add_sq (sq_pos_of_pos ht)]
  simp only [Real.sqrt_sq ht.le]

/-- The actual discrete numerator-minus-denominator log field, after
factoring the powers of `K=8n` out of each quadratic factor. -/
noncomputable def discreteField (n : ℕ) (t : ℝ) : ℝ :=
  5*(∑ j ∈ range n, Real.log (t^2+(((j:ℝ)+1)/(8*(n:ℝ)))^2)) -
    (∑ j ∈ range (8*n), Real.log (t^2+(((j:ℝ)+1)/(8*(n:ℝ)))^2)) -
      2*Real.pi*(8*(n:ℝ))*t

/-- Uniform compact-family Riemann-sum error, independent of `t>0`.
This discharges the discrete-field approximation in Part IV.A.2. -/
theorem discreteField_le (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    discreteField n t ≤ (8*(n:ℝ))*compactField t +
      10*Real.log (16*(n:ℝ)) + 10 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnum := sum_log_le_integral (sq_pos_of_pos ht)
    (by linarith : (1:ℝ) ≤ 8*(n:ℝ)) (show 1 ≤ n by omega)
    (by linarith : (n:ℝ) ≤ 8*(n:ℝ))
  have hden := integral_le_sum_log (sq_pos_of_pos ht)
    (by positivity : (0:ℝ) < 8*(n:ℝ)) (8*n)
  have hα : (n:ℝ)/(8*(n:ℝ)) = 1/8 := by field_simp [hnR.ne']
  have hK : ((8*n:ℕ):ℝ)/(8*(n:ℝ)) = 1 := by push_cast; field_simp [hnR.ne']
  rw [hα] at hnum
  rw [hK] at hden
  unfold discreteField compactField
  have h16 : 2*(8*(n:ℝ)) = 16*(n:ℝ) := by ring
  rw [h16] at hnum
  linarith

end KTheta.Stage3.Arch

end CompactField
