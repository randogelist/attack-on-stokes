import Zeta7Spine.PositivePolynomialIntegral
import Zeta7Spine.PolynomialMomentFunctional
import Zeta7Spine.AffineMomentDeterminant
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Ring

/-!
# B09: rational seed exclusion from a positive moment realization

The finite rational numerator certificate is linked to a positive-half-line
measure by its monomial moments. The bridge explicitly expands each tested
polynomial square into a finite double sum. Integrability of the monomials
therefore proves integrability of the tested square, and their moment identities
prove its exact integral value. Neither square-integral positivity nor the
tested-square integral identity is assumed.

A nonzero coefficient vector and a nonpositive certificate numerator exclude
the rational seed from the represented real parameter. The final specialization
uses the actual zeta-seven value and the published affine moment constructors.
It still requires the analytic monomial realization and its integrability;
this file does not construct that measure or prove those analytic identities.

Prepared source and static inspection are distinct from a native work pass or
final certification. This bridge is independent of the finite-seed constructor
bridge.
-/

set_option autoImplicit false

open Polynomial MeasureTheory Set
open scoped BigOperators MeasureTheory

namespace Zeta7Spine.RationalSeedBridge

/-- A rational affine moment sequence evaluated at a rational seed. -/
def affineMoments (a b : ℕ → ℚ) (q : ℚ) : ℕ → ℚ :=
  fun k => a k + q * b k

noncomputable section

/-- The E10 rational coefficient polynomial, mapped exactly to real coefficients. -/
def realCoefficientPolynomial {n : ℕ} (c : Fin n → ℚ) : ℝ[X] :=
  (PolynomialMomentFunctional.coefficientPolynomial c).map (Rat.castHom ℝ)

/-- A nonzero rational coefficient remains nonzero after passing to the reals. -/
theorem realCoefficientPolynomial_ne_zero {n : ℕ} (c : Fin n → ℚ)
    (hc : ∃ i, c i ≠ 0) : realCoefficientPolynomial c ≠ 0 := by
  unfold realCoefficientPolynomial
  exact (Polynomial.map_ne_zero_iff
    (show Function.Injective (Rat.castHom ℝ) from Rat.cast_injective)).2
      (PolynomialMomentFunctional.coefficientPolynomial_ne_zero c hc)

/-- Real evaluation is the finite power sum with the original rational coefficients. -/
theorem realCoefficientPolynomial_eval {n : ℕ} (c : Fin n → ℚ) (t : ℝ) :
    (realCoefficientPolynomial c).eval t =
      ∑ i : Fin n, (c i : ℝ) * t ^ i.val := by
  simp only [realCoefficientPolynomial, Polynomial.eval_map,
    PolynomialMomentFunctional.coefficientPolynomial, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Rat.coe_castHom]

/-- Pointwise finite expansion of the actual shifted square. -/
theorem shifted_square_eval {n : ℕ} (c : Fin n → ℚ) (ε : ℕ) (t : ℝ) :
    t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ) =
      ∑ i : Fin n, ∑ l : Fin n,
        ((c i : ℝ) * (c l : ℝ)) * t ^ (i.val + l.val + ε) := by
  rw [realCoefficientPolynomial_eval]
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  simp only [pow_add]
  ring

/-- Monomial integrability proves integrability of the tested square by finite expansion. -/
theorem shifted_square_integrable {n : ℕ} (μ : Measure ℝ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ)))) (c : Fin n → ℚ) (ε : ℕ) :
    Integrable (fun t : ℝ =>
      t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ))) := by
  have heq :
      (fun t : ℝ => t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ)) =
      (fun t : ℝ => ∑ i : Fin n, ∑ l : Fin n,
        ((c i : ℝ) * (c l : ℝ)) * t ^ (i.val + l.val + ε)) :=
    funext (shifted_square_eval c ε)
  rw [heq]
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro l _
  exact (hint (i.val + l.val + ε)).const_mul ((c i : ℝ) * (c l : ℝ))

/-- Integrating the finite square expansion gives its exact moment quadratic form. -/
theorem integral_shifted_square {n : ℕ} (μ : Measure ℝ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ)))) (c : Fin n → ℚ) (ε : ℕ) :
    (∫ t in Ioi (0 : ℝ),
      t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ) ∂μ) =
      ∑ i : Fin n, ∑ l : Fin n, ((c i : ℝ) * (c l : ℝ)) *
        (∫ t in Ioi (0 : ℝ), t ^ (i.val + l.val + ε) ∂μ) := by
  have hterm (i l : Fin n) :
      Integrable (fun t : ℝ =>
        ((c i : ℝ) * (c l : ℝ)) * t ^ (i.val + l.val + ε))
        (μ.restrict (Ioi (0 : ℝ))) :=
    (hint (i.val + l.val + ε)).const_mul ((c i : ℝ) * (c l : ℝ))
  calc
    (∫ t in Ioi (0 : ℝ),
        t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ) ∂μ) =
        ∫ t in Ioi (0 : ℝ), ∑ i : Fin n, ∑ l : Fin n,
          ((c i : ℝ) * (c l : ℝ)) * t ^ (i.val + l.val + ε) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (shifted_square_eval c ε))
    _ = ∑ i : Fin n, ∫ t in Ioi (0 : ℝ), ∑ l : Fin n,
          ((c i : ℝ) * (c l : ℝ)) * t ^ (i.val + l.val + ε) ∂μ :=
      integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum Finset.univ (fun l _ => hterm i l))
    _ = ∑ i : Fin n, ∑ l : Fin n, ((c i : ℝ) * (c l : ℝ)) *
          (∫ t in Ioi (0 : ℝ), t ^ (i.val + l.val + ε) ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ (fun l _ => hterm i l)]
      apply Finset.sum_congr rfl
      intro l _
      exact integral_const_mul _ _

/-- Rational monomial values give the exact real cast of the E10 finite certificate value. -/
theorem integral_shifted_square_eq_quadraticValue {n : ℕ}
    (μ : Measure ℝ) (m : ℕ → ℚ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ))))
    (hmoment : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), t ^ k ∂μ) = (m k : ℝ))
    (c : Fin n → ℚ) (ε : ℕ) :
    (∫ t in Ioi (0 : ℝ),
      t ^ ε * ((realCoefficientPolynomial c).eval t) ^ (2 : ℕ) ∂μ) =
      (PolynomialMomentFunctional.quadraticValue m ε c : ℝ) := by
  rw [integral_shifted_square μ hint c ε]
  simp only [PolynomialMomentFunctional.quadraticValue, Rat.cast_sum, Rat.cast_mul,
    hmoment]

/-- A nonpositive finite numerator excludes its rational seed from a positive moment parameter. -/
theorem ne_of_quadraticNumerator_nonpos {n : ℕ}
    (a b : ℕ → ℚ) (x : ℝ) (q : ℚ) (μ : Measure ℝ)
    (hμ : PositivePolynomialIntegral.PositiveIntervalMass μ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ))))
    (hmoment : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), t ^ k ∂μ) =
      (a k : ℝ) + x * (b k : ℝ))
    (ε : ℕ) (c : Fin n → ℚ) (hc : ∃ i, c i ≠ 0)
    (hcertificate : PolynomialMomentFunctional.quadraticNumerator
      (affineMoments a b q) ε c ≤ 0) :
    (q : ℝ) ≠ x := by
  intro hqx
  have hmomentq (k : ℕ) : (∫ t in Ioi (0 : ℝ), t ^ k ∂μ) =
      (affineMoments a b q k : ℝ) := by
    rw [hmoment k]
    simp only [affineMoments, Rat.cast_add, Rat.cast_mul, hqx]
  have hpositive := PositivePolynomialIntegral.integral_pow_mul_sq_pos
    μ hμ (realCoefficientPolynomial c) (realCoefficientPolynomial_ne_zero c hc) ε
      (shifted_square_integrable μ hint c ε)
  have hvalue := integral_shifted_square_eq_quadraticValue
    μ (affineMoments a b q) hint hmomentq c ε
  rw [hvalue] at hpositive
  have hnonpos :
      (PolynomialMomentFunctional.quadraticValue (affineMoments a b q) ε c : ℝ) ≤ 0 :=
    Rat.cast_nonpos.mpr
      ((PolynomialMomentFunctional.quadraticNumerator_nonpos_iff
        (affineMoments a b q) ε c).mp hcertificate)
  exact (not_lt_of_ge hnonpos) hpositive

/-- The receiver for the published affine Bernoulli and residue moment constructors. -/
theorem moment_seed_ne_of_numerator_nonpos {h n : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (x : ℝ) (q : ℚ) (μ : Measure ℝ)
    (hμ : PositivePolynomialIntegral.PositiveIntervalMass μ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ))))
    (hmoment : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), t ^ k ∂μ) =
      (AffineMomentDeterminant.momentIntercept W poles k : ℝ) +
        x * (AffineMomentDeterminant.momentSlope W poles k : ℝ))
    (ε : ℕ) (c : Fin n → ℚ) (hc : ∃ i, c i ≠ 0)
    (hcertificate : PolynomialMomentFunctional.quadraticNumerator
      (affineMoments (AffineMomentDeterminant.momentIntercept W poles)
        (AffineMomentDeterminant.momentSlope W poles) q) ε c ≤ 0) :
    (q : ℝ) ≠ x :=
  ne_of_quadraticNumerator_nonpos
    (AffineMomentDeterminant.momentIntercept W poles)
    (AffineMomentDeterminant.momentSlope W poles) x q μ hμ hint hmoment ε c hc hcertificate

/-- Actual-zeta specialization, with the analytic monomial realization stated explicitly. -/
theorem zeta7_seed_ne_of_numerator_nonpos {h n : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (q : ℚ) (μ : Measure ℝ)
    (hμ : PositivePolynomialIntegral.PositiveIntervalMass μ)
    (hint : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k)
      (μ.restrict (Ioi (0 : ℝ))))
    (hmoment : ∀ k : ℕ, (∫ t in Ioi (0 : ℝ), t ^ k ∂μ) =
      (AffineMomentDeterminant.momentIntercept W poles k : ℝ) +
        (riemannZeta (7 : ℂ)).re * (AffineMomentDeterminant.momentSlope W poles k : ℝ))
    (ε : ℕ) (c : Fin n → ℚ) (hc : ∃ i, c i ≠ 0)
    (hcertificate : PolynomialMomentFunctional.quadraticNumerator
      (affineMoments (AffineMomentDeterminant.momentIntercept W poles)
        (AffineMomentDeterminant.momentSlope W poles) q) ε c ≤ 0) :
    (q : ℝ) ≠ (riemannZeta (7 : ℂ)).re :=
  moment_seed_ne_of_numerator_nonpos W poles (riemannZeta (7 : ℂ)).re q
    μ hμ hint hmoment ε c hc hcertificate

end

end Zeta7Spine.RationalSeedBridge
