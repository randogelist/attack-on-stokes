import Mathlib

/-!
The exact effect of scaling every configuration node on its Vandermonde
 determinant.  These candidate declarations require external Lean compilation
and axiom audit.  They do not prove the logarithmic-energy budget.
-/

open Finset
open scoped BigOperators
namespace KTheta.ConfigurationVandermondeScale
noncomputable section

/-- Scaling the node itself by `K` scales the squared-node Vandermonde
by one factor `K^(2*j)` for each column `j`.  This is an unconditional
finite-dimensional identity and remains valid even for coinciding nodes. -/
theorem det_scaled (m : ℕ) (K : ℝ) (x : Fin m → ℝ) :
    (Matrix.vandermonde (fun i => (K * x i)^2)).det =
      (∏ j : Fin m, (K^2)^(j:ℕ)) *
        (Matrix.vandermonde (fun i => (x i)^2)).det := by
  have hm : Matrix.vandermonde (fun i => (K * x i)^2) =
      Matrix.of (fun i j : Fin m => (K^2)^(j:ℕ) *
        (Matrix.vandermonde (fun i => (x i)^2)) i j) := by
    ext i j
    simp only [Matrix.vandermonde, Matrix.of_apply, mul_pow]
  rw [hm, Matrix.det_mul_row]

/-- The exact logarithmic scaling, without invoking positivity of the
Vandermonde determinant; it only needs to be nonzero. -/
theorem log_det_scaled (m : ℕ) (K : ℝ) (hK : 0 < K)
    (x : Fin m → ℝ)
    (hdet : (Matrix.vandermonde (fun i => (x i)^2)).det ≠ 0) :
    2 * Real.log (Matrix.vandermonde (fun i => (K * x i)^2)).det =
      2 * (∑ j : Fin m, ((j:ℕ):ℝ) * (2 * Real.log K)) +
        2 * Real.log (Matrix.vandermonde (fun i => (x i)^2)).det := by
  rw [det_scaled, Real.log_mul (by positivity) hdet,
    Real.log_prod (fun (j : Fin m) _ => (by positivity : (K^2)^j.val ≠ 0))]
  simp only [Real.log_pow, Nat.cast_ofNat]
  ring

end
end KTheta.ConfigurationVandermondeScale
