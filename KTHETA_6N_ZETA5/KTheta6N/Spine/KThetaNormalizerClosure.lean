import KTheta6N.Spine.KThetaStage2Positive
import KTheta6N.Spine.KThetaNormalizerIntegral
import KTheta6N.Spine.KThetaNormalizerProfile

/-!
A positive rational normalizer route for the exact compact polynomial.

No primitive part or rational content is used. The integer lift, eventual
positivity of the rational multiplier, and its logarithmic rate remain
explicit hypotheses. Positivity of the raw determinant is supplied by the
proved moment representation. Source prepared without local Lean execution.
-/

namespace KTheta.Normalizer

open Polynomial Filter
open scoped BigOperators

noncomputable section

/-- An integer lift of a constant rational multiple has the original degree
bound. Positivity and nonzero multipliers are unnecessary for this step. -/
theorem natDegree_of_lift (n : ℕ) (m : ℚ) (Q : Polynomial ℤ)
    (hmap : Q.map (algebraMap ℤ ℚ) = C m * Family.F n) :
    Q.natDegree ≤ 6*n := by
  by_cases hQ : Q = 0
  · simp only [hQ, Polynomial.natDegree_zero, Nat.zero_le]
  have hlc : Q.leadingCoeff ≠ 0 := fun h => hQ (Polynomial.leadingCoeff_eq_zero.mp h)
  have hlcQ : (algebraMap ℤ ℚ) Q.leadingCoeff ≠ 0 := by
    change (Q.leadingCoeff : ℚ) ≠ 0
    exact_mod_cast hlc
  have hdegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero
    (p := Q) (algebraMap ℤ ℚ) hlcQ
  calc
    Q.natDegree = (Q.map (algebraMap ℤ ℚ)).natDegree := hdegree.symm
    _ = (C m * Family.F n).natDegree := congrArg Polynomial.natDegree hmap
    _ ≤ (C m).natDegree + (Family.F n).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 6*n := by
      simpa only [Polynomial.natDegree_C, zero_add] using Family.F_natDegree_le n

/-- Evaluation commutes with the exact integer-lift identity. -/
theorem eval_of_lift (n : ℕ) (m : ℚ) (Q : Polynomial ℤ)
    (hmap : Q.map (algebraMap ℤ ℚ) = C m * Family.F n) :
    aeval KTheta.xi Q = (m : ℝ) * KTheta.rawValue n := by
  have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
    Subsingleton.elim _ _
  have h := congrArg
    (fun P : Polynomial ℚ => P.eval₂ (algebraMap ℚ ℝ) KTheta.xi) hmap
  simp only [Polynomial.eval₂_map, hcomp, Polynomial.eval₂_mul,
    Polynomial.eval₂_C] at h
  change Q.eval₂ (algebraMap ℤ ℝ) KTheta.xi =
    (m : ℝ) * (Family.F n).eval₂ (algebraMap ℚ ℝ) KTheta.xi
  exact h

/-- Every exponent strictly below B-A is available for the normalized
integer polynomials. The rate assumptions need not be attained exactly. -/
theorem estimateAt_of_normalizer (m : ℕ → ℚ) (Q : ℕ → Polynomial ℤ)
    (A B c : ℝ)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hinteger : ∀ᶠ n : ℕ in atTop,
      (Q n).map (algebraMap ℤ ℚ) = C (m n) * Family.F n)
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-B))
    (hnormalizer : RateUpper (fun n : ℕ => Real.log (m n : ℝ)) A)
    (hc : c < B-A) : Criterion.EstimateAt KTheta.xi Q c := by
  let ε : ℝ := (B-A-c)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  unfold Criterion.EstimateAt
  filter_upwards [hpositive, hinteger, harch ε hε, hnormalizer ε hε,
    eventually_ge_atTop (1 : ℕ)] with n hm hmap hraw hnorm hn
  have hmR : 0 < (m n : ℝ) := by exact_mod_cast hm
  have hrawPos : 0 < rawValue n := Positive.rawValue_pos n
  have heval := eval_of_lift n (m n) (Q n) hmap
  have hQpos : 0 < aeval KTheta.xi (Q n) := by
    rw [heval]
    exact mul_pos hmR hrawPos
  have hlog : Real.log (aeval KTheta.xi (Q n)) =
      Real.log (m n : ℝ) + Real.log (rawValue n) := by
    rw [heval, Real.log_mul hmR.ne' hrawPos.ne']
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoeff : (A+ε) + (-B+ε) < -c := by dsimp [ε]; linarith
  have hscaled := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos hnR)
  have hQlog : Real.log (aeval KTheta.xi (Q n)) < -c*(n : ℝ)^2 := by
    rw [hlog]
    linarith only [hraw, hnorm, hscaled]
  refine ⟨natDegree_of_lift n (m n) (Q n) hmap, hQpos, ?_⟩
  calc
    aeval KTheta.xi (Q n) = Real.exp (Real.log (aeval KTheta.xi (Q n))) :=
      (Real.exp_log hQpos).symm
    _ < Real.exp (-c*(n : ℝ)^2) := Real.exp_lt_exp.mpr hQlog

/-- Direct closure when an integer-polynomial sequence has already been
specified. A positive gap between the two logarithmic rates suffices. -/
theorem irrational_of_normalizer_sequence (m : ℕ → ℚ) (Q : ℕ → Polynomial ℤ)
    (A B : ℝ)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hinteger : ∀ᶠ n : ℕ in atTop,
      (Q n).map (algebraMap ℤ ℚ) = C (m n) * Family.F n)
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-B))
    (hnormalizer : RateUpper (fun n : ℕ => Real.log (m n : ℝ)) A)
    (hgap : A < B) : Irrational KTheta.xi := by
  have hc : 0 < (B-A)/2 := by linarith
  have hcGap : (B-A)/2 < B-A := by linarith
  exact Criterion.irrational_of_estimateAt KTheta.xi Q hc
    (estimateAt_of_normalizer m Q A B ((B-A)/2)
      hpositive hinteger harch hnormalizer hcGap)

/-- Eventual existence of integer lifts is enough. The sequence is chosen
only to invoke the existing integer-polynomial criterion; outside the
integrality range it is set to zero and imposes no extra hypothesis. -/
theorem irrational_actual_of_normalizer (m : ℕ → ℚ) (A B : ℝ)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hinteger : ∀ᶠ n : ℕ in atTop, ∃ Q : Polynomial ℤ,
      Q.map (algebraMap ℤ ℚ) = C (m n) * Family.F n)
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-B))
    (hnormalizer : RateUpper (fun n : ℕ => Real.log (m n : ℝ)) A)
    (hgap : A < B) : Irrational (riemannZeta (5 : ℂ)).re := by
  classical
  let Q : ℕ → Polynomial ℤ := fun n =>
    if h : ∃ P : Polynomial ℤ, P.map (algebraMap ℤ ℚ) = C (m n) * Family.F n
    then Classical.choose h else 0
  have hQ : ∀ᶠ n : ℕ in atTop,
      (Q n).map (algebraMap ℤ ℚ) = C (m n) * Family.F n := by
    filter_upwards [hinteger] with n hn
    dsimp only [Q]
    rw [dif_pos hn]
    exact Classical.choose_spec hn
  exact irrational_of_normalizer_sequence m Q A B
    hpositive hQ harch hnormalizer hgap

/-- Exact positive gap for the proposed compact normalizer growth rate. -/
theorem compact_rate_gap :
    (976/25 : ℝ) - (5746763/150000 : ℝ) = (109237/150000 : ℝ) := by
  norm_num

/-- The desired compact application. Positivity, integrality, the raw
archimedean rate, and the proposed normalizer rate remain explicit premises. -/
theorem irrational_actual_of_compact_normalizer (m : ℕ → ℚ)
    (hpositive : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hinteger : ∀ᶠ n : ℕ in atTop, ∃ Q : Polynomial ℤ,
      Q.map (algebraMap ℤ ℚ) = C (m n) * Family.F n)
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-(976/25 : ℝ)))
    (hnormalizer : RateUpper (fun n : ℕ => Real.log (m n : ℝ))
      (5746763/150000 : ℝ)) : Irrational (riemannZeta (5 : ℂ)).re := by
  apply irrational_actual_of_normalizer m (5746763/150000) (976/25)
    hpositive hinteger harch hnormalizer
  norm_num

/-- Exact finite-prime logarithmic accounting converts a lower bound for
the weighted local-depth sum into an upper bound for the normalizer. -/
theorem normalizer_rate_of_prime_sum
    (s : ℕ → Finset ℕ) (L : ℕ → ℕ → ℤ) (A : ℝ)
    (hsum : RateLower (fun n : ℕ =>
      ∑ p ∈ (s n).filter Nat.Prime, (L n p : ℝ) * Real.log (p : ℝ)) (-A)) :
    RateUpper (fun n : ℕ => Real.log (Normalization.mN s L n : ℝ)) A := by
  intro ε hε
  filter_upwards [hsum ε hε] with n hn
  change Real.log (Normalization.normalizer (s n) (L n) : ℝ) ≤
    (A+ε)*(n : ℝ)^2
  rw [Normalization.log_normalizer]
  linarith only [hn]

/-- Apply the route to the explicit prime product. Positivity and integer
lifts are now conclusions of the imported finite local-valuation theorem;
the local bounds include every prime outside the selected support. -/
theorem irrational_actual_of_prime_product
    (s : ℕ → Finset ℕ) (L : ℕ → ℕ → ℤ) (A B : ℝ)
    (hlocal : ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (s n) (L n))
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-B))
    (hnormalizer : RateUpper
      (fun n : ℕ => Real.log (Normalization.mN s L n : ℝ)) A)
    (hgap : A < B) : Irrational (riemannZeta (5 : ℂ)).re := by
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < Normalization.mN s L n :=
    Filter.Eventually.of_forall fun n => Normalization.normalizer_pos (s n) (L n)
  have hinteger : ∀ᶠ n : ℕ in atTop, ∃ Q : Polynomial ℤ,
      Q.map (algebraMap ℤ ℚ) = C (Normalization.mN s L n) * Family.F n := by
    filter_upwards [hlocal] with n hn
    have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
    simpa only [hcast] using Normalization.integral_mN s L n hn
  exact irrational_actual_of_normalizer (Normalization.mN s L) A B
    hpositive hinteger harch hnormalizer hgap

/-- The compact constant specialization for the explicit prime product.
The remaining hypotheses are displayed directly: local coefficient
integrality at all primes, the weighted prime-depth rate, and the raw
archimedean rate. -/
theorem irrational_actual_of_compact_prime_product
    (s : ℕ → Finset ℕ) (L : ℕ → ℕ → ℤ)
    (hlocal : ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (s n) (L n))
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-(976/25 : ℝ)))
    (hsum : RateLower (fun n : ℕ =>
      ∑ p ∈ (s n).filter Nat.Prime, (L n p : ℝ) * Real.log (p : ℝ))
      (-(5746763/150000 : ℝ))) : Irrational (riemannZeta (5 : ℂ)).re := by
  exact irrational_actual_of_prime_product s L (5746763/150000) (976/25)
    hlocal harch (normalizer_rate_of_prime_sum s L (5746763/150000) hsum) (by norm_num)

/-- The fully specified exponent schedule and cutoff. All three remaining
obligations are visible: its local bounds at every prime, its weighted
prime-sum rate, and the raw determinant's archimedean rate. -/
theorem irrational_actual_of_explicit_profile
    (hlocal : ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (Finset.range (12*n+1))
        (Normalization.Profile.L n))
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-(976/25 : ℝ)))
    (hsum : RateLower (fun n : ℕ =>
      ∑ p ∈ (Finset.range (12*n+1)).filter Nat.Prime,
        (Normalization.Profile.L n p : ℝ) * Real.log (p : ℝ))
      (-(5746763/150000 : ℝ))) : Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_actual_of_compact_prime_product
    (fun n : ℕ => Finset.range (12*n+1)) Normalization.Profile.L hlocal harch hsum

end

end KTheta.Normalizer
