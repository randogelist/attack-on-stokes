import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZICore
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePolynomial

/-!
# Monomial phases for the all-prime OZI averages

The frequency multiplies the leading coefficient. A positive integer
multiple preserves irrationality. For a rational coefficient its positive
denominator makes every phase integral.
-/

noncomputable section
namespace BKQ
open Filter Polynomial
open scoped Topology

private theorem ozi_frequency_mul (m : ℕ) (u v : ℝ) :
    phaseChar (m : ℤ) (u * v) = phaseChar 1 (((m : ℝ) * v) * u) := by
  unfold phaseChar
  congr 1
  push_cast
  ring

private theorem ozi_integral_character (n : ℤ) : phaseChar 1 (n : ℝ) = 1 := by
  unfold phaseChar
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨n, ?_⟩
  push_cast
  ring

/-- Every positive frequency has mean zero under prime polynomial
equidistribution when the selected odd value is irrational. -/
theorem oziModel_zero (hw : PrimePolynomialWeyl) (k b : ℕ)
    (hk : Irrational (oddValue k)) :
    Tendsto (oziMean (oziModel k b)) atTop (𝓝 0) := by
  let a := ((b + 1 : ℕ) : ℝ) * oddValue k
  let Q : Polynomial ℝ := C a * X ^ (k + 1)
  have ha : Irrational a := hk.natCast_mul (Nat.succ_ne_zero b)
  have hdeg : Q.natDegree = k + 1 := natDegree_C_mul_X_pow _ _ ha.ne_zero
  have hirr : Irrational Q.leadingCoeff := by
    simpa only [Q, leadingCoeff_C_mul_X_pow] using ha
  have heval (p : ℕ) : phaseChar 1 (Q.eval (p : ℝ)) = oziModel k b p := by
    rw [oziModel, ozi_frequency_mul (b + 1)]
    simp only [Q, eval_mul, eval_C, eval_pow, eval_X, a]
  have hlim := hw Q (by rw [hdeg]; exact Nat.succ_pos k) hirr
  simp only [heval] at hlim
  exact hlim

/-- With the index b = denominator − 1 the character is identically
one, including on arguments that are not prime. -/
theorem oziModel_rational (k : ℕ) (hk : ¬ Irrational (oddValue k)) :
    ∃ b : ℕ, oziModel k b = fun _ => 1 := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hk
  have hd : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.den_pos
  have hc : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    rw [Rat.cast_def, mul_div_cancel₀ _ hden]
  refine ⟨r.den - 1, ?_⟩
  funext p
  rw [oziModel, hd, hr, ozi_frequency_mul, hc]
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
    ozi_integral_character (r.num * (p : ℤ) ^ (k + 1))

end BKQ
end
