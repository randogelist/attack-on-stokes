import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

/-! # Subring determinants and finite permutation bounds -/

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

/-- Compute the determinant in the subring and map it into the complex numbers. -/
theorem det_integral {d : ℕ} (R : Subring ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i j, A i j ∈ R) : A.det ∈ R := by
  let B : Matrix (Fin d) (Fin d) R := Matrix.of fun i j => ⟨A i j, h i j⟩
  have he : R.subtype.mapMatrix B = A := Matrix.ext fun _ _ => rfl
  have hdet := RingHom.map_det R.subtype B
  rw [he] at hdet
  rw [← hdet]
  exact B.det.property

theorem perm_count (d : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin d))).card ≤ d ^ d := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact Nat.factorial_le_pow d

theorem perm_sign_cases {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign σ = 1 ∨ Equiv.Perm.sign σ = -1 :=
  Int.units_eq_one_or _

end Secondgen.Admission.OZDIAsym.NumericalDensity
