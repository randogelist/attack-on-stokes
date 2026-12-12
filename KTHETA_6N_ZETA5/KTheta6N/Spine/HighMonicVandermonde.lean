import KTheta6N.Spine.HighMonicCertificate
import KTheta6N.Spine.HighDetSquare

/-!
# Arbitrary-exponent Vandermonde factorization

This candidate applies the explicit integer monic-remainder certificate.
It gives the full product of pairwise node differences for generalized
alternants, including repeated nodes. It also supplies a zero-safe p-adic
bridge for the actual KTheta node lifts, conditional on a separate
divisibility bound for that product. No claim is made about the complete
frozen determinant, residue weights, or any high-prime budget. External
Lean compilation and theorem-level axiom audit remain required.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.HighMonicVandermonde
noncomputable section

/-- Every integer generalized alternant factors through the ordinary
Vandermonde determinant using the explicit monic-remainder coefficients. -/
theorem alternant_factor (m : ℕ) (x : Fin m → ℤ) (e : Fin m → ℕ) :
    ThirdDetCollision.alternant m x e =
      (Matrix.vandermonde x).det *
        (HighMonicCertificate.powerCoefficients m x e).det := by
  have hm : Matrix.of (fun i j => x i ^ e j) =
      Matrix.vandermonde x * HighMonicCertificate.powerCoefficients m x e := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    exact HighMonicCertificate.powerCoefficients_spec m x e i j
  change (Matrix.of (fun i j => x i ^ e j)).det = _
  rw [hm, Matrix.det_mul]

/-- The full Vandermonde product divides every integer generalized
alternant. It is a product theorem, including repeated nodes and exponents;
no invalid multiplication of pairwise divisibility claims is used. -/
theorem alternant_vandermonde_dvd (m : ℕ) (x : Fin m → ℤ) (e : Fin m → ℕ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) ∣
      ThirdDetCollision.alternant m x e := by
  refine ⟨(HighMonicCertificate.powerCoefficients m x e).det, ?_⟩
  rw [alternant_factor m x e, Matrix.det_vandermonde]

/-- The exact pairwise product for integer lifts of the actual nodes. -/
def actualDifferenceProduct (m : ℕ) (a : Fin m → ℕ) : ℤ :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
    (ThirdDetCollision.nodeInt (a j) - ThirdDetCollision.nodeInt (a i))

theorem actualDifferenceProduct_dvd (m : ℕ) (a : Fin m → ℕ)
    (e : Fin m → ℕ) :
    actualDifferenceProduct m a ∣
      ThirdDetCollision.alternant m (fun i => ThirdDetCollision.nodeInt (a i)) e := by
  exact alternant_vandermonde_dvd m (fun i => ThirdDetCollision.nodeInt (a i)) e

/-- Once a product-divisibility estimate has been supplied, the full
generalized alternant at the actual rational nodes inherits that depth as a
constant polynomial. The product estimate is an explicit hypothesis. -/
theorem actual_alternant_depth_of_product (p m t : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (e : Fin m → ℕ)
    (hproduct : (p : ℤ)^t ∣ actualDifferenceProduct m a) :
    Apery.GV p (C ((Matrix.of fun i j => Family.node (a i) ^ e j).det)) (t : ℚ) := by
  rw [← ThirdDetCollision.actual_node_alternant_cast]
  apply Apery.GV.C
  apply FourthHighCluster.VG_int_of_pow_dvd
  exact dvd_trans hproduct (actualDifferenceProduct_dvd m a e)

end
end KTheta.HighMonicVandermonde
