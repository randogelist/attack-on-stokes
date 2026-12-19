import OZDI_asym.FixedOdd.Weights
import OZDI_asym.FixedOdd.Dominance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative lower bound for integer polynomials at two complex numbers. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

private theorem sum_exponents (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e => e) = deg2 d := by
  rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two, deg2]

private theorem positive_exponent (P : MvPolynomial (Fin 2) ℤ) (hp : 0 < P.totalDegree) :
    ∃ d ∈ P.support, 0 < deg2 d := by
  by_contra he
  apply (not_le_of_gt hp)
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le ?_
  intro d hd
  rw [sum_exponents]
  exact le_of_not_gt (fun h => he ⟨d, hd, h⟩)

private theorem coeff_lower (P : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ)
    (hd : d ∈ P.support) : (1 : ℝ) ≤ |((P.coeff d : ℤ) : ℝ)| := by
  have ha : (0 : ℤ) < |P.coeff d| := abs_pos.mpr (MvPolynomial.mem_support_iff.mp hd)
  have hi : (1 : ℤ) ≤ |P.coeff d| := by omega
  exact_mod_cast hi

private theorem term_norm (u : Fin 2 → ℂ) (X r : ℝ) (h₀ : ‖u 0‖ = X)
    (h₁ : ‖u 1‖ = X * r) (d : Fin 2 →₀ ℕ) (c : ℤ) :
    ‖algebraMap ℤ ℂ c * ∏ i, u i ^ d i‖ = |(c : ℝ)| * weight X r d := by
  rw [show algebraMap ℤ ℂ c = (c : ℂ) by simp, Fin.prod_univ_two,
    Complex.norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_pow,
    Complex.norm_pow, h₀, h₁,
    mul_pow, weight, deg2, pow_add]
  ring

/-- Order the monomial norms geometrically. The leading coefficient need
only be a nonzero integer, and the phases of the inputs are arbitrary. -/
theorem polynomial_margin (u : Fin 2 → ℂ) (X r H : ℝ) (D : ℕ)
    (h₀ : ‖u 0‖ = X) (h₁ : ‖u 1‖ = X * r)
    (hX : 0 < X) (hr : 1 < r) (hD : r ^ D ≤ X)
    (hH : 0 ≤ H) (hgap : 9 * H ≤ 5 * (r - 1))
    (P : MvPolynomial (Fin 2) ℤ) (hp : 0 < P.totalDegree)
    (hdeg : P.totalDegree ≤ D) (hcoeff : ∀ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| ≤ H) :
    (4 / 9 : ℝ) * X ≤ ‖MvPolynomial.aeval u P‖ := by
  have hone : 1 ≤ X := (one_le_pow₀ hr.le).trans hD
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hw (d : Fin 2 →₀ ℕ) (_hd : d ∈ P.support) : 0 < weight X r d :=
    mul_pos (pow_pos hX _) (pow_pos hr0 _)
  have hbound (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) : deg2 d ≤ D := by
    rw [← sum_exponents]
    exact (MvPolynomial.le_totalDegree hd).trans hdeg
  obtain ⟨i, hi, hpos⟩ := positive_exponent P hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (mul_le_mul_of_nonneg_left (weight_ge X r hone hr i hpos)
    (by norm_num : (0 : ℝ) ≤ 4 / 9)).trans ?_
  refine dominant_sum P.support (weight X r)
    (fun d => algebraMap ℤ ℂ (P.coeff d) * ∏ j, u j ^ d j) r H hr hH hgap hw ?_ ?_ i hi
  · intro d hd e he hne
    exact weights_separated X r D hX hr hD d e (hbound d hd) (hbound e he) hne
  · intro d hd
    rw [term_norm u X r h₀ h₁]
    exact ⟨le_mul_of_one_le_left (hw d hd).le (coeff_lower P d hd),
      mul_le_mul_of_nonneg_right (hcoeff d hd) (hw d hd).le⟩

end Secondgen.Admission.FixedOdd

end
