import KTheta6N.Spine.HighMonicVandermonde
import KTheta6N.Spine.HighDetBridge

/-!
# Selected pole squares from a product collision budget

The two generalized alternants of a selected pole square inherit a single
integer divisibility bound on the full Vandermonde product. The pole-weight
valuation estimates remain explicit hypotheses. This is a selected-square
result, not a bound for the full frozen determinant.

Candidate only: external Lean compilation and axiom audit are required.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.HighProductSquare
noncomputable section

/-- Taking a determinant commutes with the constant polynomial embedding. -/
theorem alternant_constant (m : ℕ) (x : Fin m → ℚ) (e : Fin m → ℕ) :
    FifthHighVandermonde.alternant m (fun i => C (x i)) e =
      C ((Matrix.of fun i j => x i ^ e j).det) := by
  change (Matrix.of fun i j => C (x i) ^ e j).det =
    (Polynomial.C : ℚ →+* ℚ[X]) ((Matrix.of fun i j => x i ^ e j).det)
  rw [(Polynomial.C : ℚ →+* ℚ[X]).map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change C (x i) ^ e j = C (x i ^ e j)
  rw [map_pow]

/-- A full product collision budget supplies both alternant gains in an
actual selected square. The exact pole-weight bounds must be supplied. -/
theorem actualPoleSquare_depth_of_product (n p m t : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (rows cols : Fin m → Fin (6*n))
    (rwgt : Fin m → ℚ)
    (hweights : ∀ k, Apery.GV p (HighRankOne.poleWeight n (a k)) (rwgt k))
    (hproduct : (p : ℤ)^t ∣ HighMonicVandermonde.actualDifferenceProduct m a) :
    Apery.GV p (HighDetBridge.actualPoleSquare n m a rows cols).det
      (((t : ℚ) + ∑ k, rwgt k) + t) := by
  have hr := HighMonicVandermonde.actual_alternant_depth_of_product p m t a
    (fun j => (rows j).val) hproduct
  have hc := HighMonicVandermonde.actual_alternant_depth_of_product p m t a
    (fun j => (cols j).val) hproduct
  have hw : Apery.GV p (∏ k, HighRankOne.poleWeight n (a k)) (∑ k, rwgt k) := by
    apply Apery.GV.prod Finset.univ
    intro k hk
    exact hweights k
  rw [HighDetBridge.actualPoleSquare_eq_gram, HighDetBridge.generalizedGram_det,
    alternant_constant, alternant_constant]
  exact (hr.mul hw).mul hc

end
end KTheta.HighProductSquare
