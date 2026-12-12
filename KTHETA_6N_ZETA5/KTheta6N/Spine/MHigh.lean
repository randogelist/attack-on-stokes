import KTheta6N.Spine.N3HighAssembly

/-!
Candidate arithmetic building blocks for the two-node case of the high-prime
minor method. The quantities below are integer alternants. They establish the
p² gain for the product of two 2-by-2 minors when each pair of nodes is in
one residue class. They do not assert the required valuations for the actual
pencil, do not control mixed background minors, and do not prove any of the
three high-strip budgets. No local Lean execution has been performed.
-/

open scoped BigOperators

namespace KTheta.NextStage.High

/-- Two by two alternant at arbitrary natural exponents. -/
def alternant2 (x y : ℤ) (r s : ℕ) : ℤ := x^r * y^s - y^r * x^s

/-- Power evaluation preserves congruence, proved over the integers without
any primality or nonzero assumption on the modulus. -/
theorem dvd_pow_sub_pow_of_dvd_sub (p x y : ℤ) (h : p ∣ x - y) (k : ℕ) :
    p ∣ x^k - y^k := by
  rcases h with ⟨q, hq⟩
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨u, hu⟩
      refine ⟨x^k*q + u*y, ?_⟩
      calc
        x^(k+1) - y^(k+1) = x^k*(x-y) + (x^k-y^k)*y := by
          rw [pow_succ, pow_succ]
          ring
        _ = p * (x^k*q + u*y) := by rw [hq, hu]; ring

/-- Congruent nodes force one factor of the modulus in an arbitrary
integer two-by-two alternant. -/
theorem dvd_alternant2 (p x y : ℤ) (r s : ℕ) (h : p ∣ x - y) :
    p ∣ alternant2 x y r s := by
  rcases dvd_pow_sub_pow_of_dvd_sub p x y h r with ⟨u, hu⟩
  rcases dvd_pow_sub_pow_of_dvd_sub p x y h s with ⟨v, hv⟩
  refine ⟨u*y^s - y^r*v, ?_⟩
  unfold alternant2
  calc
    x^r*y^s - y^r*x^s = (x^r-y^r)*y^s - y^r*(x^s-y^s) := by ring
    _ = p*(u*y^s-y^r*v) := by rw [hu, hv]; ring

/-- A product of two within-class alternants carries the squared modulus.
This is the explicit t = 2 case of the two-minor Vandermonde gain. -/
theorem sq_dvd_two_alternants (p x y z w : ℤ) (r s u v : ℕ)
    (hxy : p ∣ x-y) (hzw : p ∣ z-w) :
    p^2 ∣ alternant2 x y r s * alternant2 z w u v := by
  rcases dvd_alternant2 p x y r s hxy with ⟨a, ha⟩
  rcases dvd_alternant2 p z w u v hzw with ⟨b, hb⟩
  refine ⟨a*b, ?_⟩
  rw [ha, hb]
  ring

/-- Any finite integer-weighted sum of products of within-class
alternants retains the squared modulus. This is the arithmetic part of a
2-by-2 Cauchy--Binet minor assembly; the matrix decomposition and weights
for the KTheta pencil remain to be established separately. -/
theorem sq_dvd_weighted_alternant_sum {ι : Type*} (S : Finset ι) (p : ℤ)
    (weight x y z w : ι → ℤ) (r s u v : ι → ℕ)
    (hxy : ∀ i ∈ S, p ∣ x i - y i)
    (hzw : ∀ i ∈ S, p ∣ z i - w i) :
    p^2 ∣ ∑ i ∈ S, weight i *
      (alternant2 (x i) (y i) (r i) (s i) *
       alternant2 (z i) (w i) (u i) (v i)) := by
  classical
  refine Finset.dvd_sum fun i hi => ?_
  rcases sq_dvd_two_alternants p (x i) (y i) (z i) (w i)
      (r i) (s i) (u i) (v i) (hxy i hi) (hzw i hi) with ⟨q, hq⟩
  refine ⟨weight i * q, ?_⟩
  rw [hq]
  ring

end KTheta.NextStage.High
