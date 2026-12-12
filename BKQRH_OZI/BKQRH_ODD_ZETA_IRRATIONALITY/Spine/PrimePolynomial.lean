import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimeRestriction
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Arithmetic

/-!
# Polynomial phases on the primes

A linear twist for a fixed progression changes only the lower coefficients.
The harmonic correction also has degree strictly below the leading term.
This reduces the progressions used in the moment argument to one general
equidistribution statement on all primes and fixed progression density.
-/

noncomputable section
namespace BKQ
open Filter Polynomial
open scoped Topology

/-- Polynomial equidistribution on all primes, in the single-frequency
form needed here. This is an explicit input to the reduction. -/
def PrimePolynomialWeyl : Prop :=
  ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
    Tendsto (fun X => (∑ p ∈ primeWindow 0 X, phaseChar 1 (Q.eval (p : ℝ))) /
      ((primeWindow 0 X).card : ℂ)) atTop (𝓝 0)

private theorem twisted_character (l : ℤ) (x y : ℝ) :
    phaseChar 1 ((l : ℝ) * x + y) = phaseChar l x * phaseChar 1 y := by
  unfold phaseChar
  rw [← Complex.exp_add]
  congr 1
  simp only [Int.cast_one, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- The polynomial has degree exactly 3(k+1), including at k = 0.
The nonzero frequency scales its leading coefficient by an integer. -/
private theorem twisted_polynomial (k : ℕ) {α : ℝ} (hα : Irrational α)
    (P : Polynomial ℤ) (D : ℕ) (hP : P.natDegree ≤ k + 1)
    (l : ℤ) (hl : l ≠ 0) (b : ℝ) :
    ∃ Q : Polynomial ℝ, Q.natDegree = 3 * (k + 1) ∧ Irrational Q.leadingCoeff ∧
      ∀ p : ℕ, Q.eval (p : ℝ) =
        (l : ℝ) * modelPhase k α P D p + b * ((p : ℝ) - 1) := by
  let n := 3 * (k + 1) - 1
  let a := (l : ℝ) * α
  let L : Polynomial ℝ := C a * X ^ (n + 1)
  let R : Polynomial ℝ := C b * (X - C 1) -
    C ((l : ℝ) / (D : ℝ)) * P.map (Int.castRingHom ℝ) - C a * X ^ n
  have ha : Irrational a := hα.intCast_mul hl
  have hL : L.natDegree = n + 1 := natDegree_C_mul_X_pow _ _ ha.ne_zero
  have hp : (P.map (Int.castRingHom ℝ)).natDegree ≤ n :=
    natDegree_map_le.trans (hP.trans (by unfold n; omega))
  have hR : R.natDegree ≤ n := by
    unfold R
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (natDegree_C_mul_X_pow_le a n)
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ ((natDegree_C_mul_le _ _).trans hp)
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_X_sub_C_le _).trans (by unfold n; omega))
  have hlt : R.natDegree < L.natDegree := by rw [hL]; omega
  refine ⟨L + R, ?_, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hL]
    unfold n
    omega
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt)]
    simpa only [L, leadingCoeff_C_mul_X_pow] using ha
  · intro p
    have hmap : (P.map (Int.castRingHom ℝ)).eval (p : ℝ) = polyValue P p :=
      eval_natCast_map (Int.castRingHom ℝ) P p
    have hm : polyValue (multiplier k) p = (p : ℝ) ^ n * ((p : ℝ) - 1) := by
      simp [polyValue, multiplier, n]
    simp only [L, R, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hmap,
      modelPhase, hm, a, pow_succ, div_eq_mul_inv]
    ring

theorem progressionWeyl_of_prime_polynomials (hd : FixedProgressionDensity)
    (hw : PrimePolynomialWeyl) : ProgressionWeyl := by
  intro k j α hα P D _ hP l hl
  apply levelCancellation_of_twists hd k j
  intro b
  obtain ⟨Q, hdeg, hirr, heval⟩ := twisted_polynomial k hα P D hP l hl b
  simpa only [heval, twisted_character] using hw Q (by rw [hdeg]; omega) hirr

end BKQ
end
