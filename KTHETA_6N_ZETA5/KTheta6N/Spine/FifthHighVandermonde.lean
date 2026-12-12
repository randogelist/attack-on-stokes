import KTheta6N.Spine.FourthHighCluster
import KTheta6N.Spine.HighDetSquare

/-!
# Vandermonde gains for generalized alternants

This candidate gives the complete pairwise Vandermonde factor for shifted
consecutive exponents, and for arbitrary exponents when an integral matrix
of power-reduction coefficients is supplied. The latter certificate is an
explicit remaining hypothesis; existence for the actual arbitrary exponent
sets, the frozen determinant expansion, and the high-prime budgets are not
proved here. No local Lean compilation or axiom audit has been performed.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.FifthHighVandermonde
noncomputable section

/-- A generalized alternant over any commutative coefficient ring. -/
def alternant {R : Type*} [CommRing R] (m : ℕ)
    (x : Fin m → R) (e : Fin m → ℕ) : R :=
  (Matrix.of fun i j => x i ^ e j).det

/-- A finite power-reduction certificate factors a generalized alternant
through the ordinary Vandermonde determinant. No node is assumed distinct. -/
theorem certificate_factor {R : Type*} [CommRing R] (m : ℕ)
    (x : Fin m → R) (e : Fin m → ℕ) (H : Matrix (Fin m) (Fin m) R)
    (hcert : ∀ i j, x i ^ e j = ∑ k : Fin m, x i ^ k.val * H k j) :
    alternant m x e = (Matrix.vandermonde x).det * H.det := by
  have hm : Matrix.of (fun i j => x i ^ e j) = Matrix.vandermonde x * H := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    exact hcert i j
  rw [alternant, hm, Matrix.det_mul]

/-- In particular the entire pairwise difference product divides any
integer alternant with an integer power-reduction certificate. -/
theorem integer_certificate_product_dvd (m : ℕ) (x : Fin m → ℤ)
    (e : Fin m → ℕ) (H : Matrix (Fin m) (Fin m) ℤ)
    (hcert : ∀ i j, x i ^ e j = ∑ k : Fin m, x i ^ k.val * H k j) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) ∣
      alternant m x e := by
  refine ⟨H.det, ?_⟩
  rw [certificate_factor m x e H hcert, Matrix.det_vandermonde]

/-- The certificate determinant is integral whenever all its entries are
integral in the coefficientwise p-adic sense. -/
theorem certificate_det_integral (p m : ℕ) [Fact p.Prime]
    (H : Matrix (Fin m) (Fin m) ℚ[X])
    (hH : ∀ i j, Apery.GV p (H i j) 0) : Apery.GV p H.det 0 := by
  have h := Apery.det_GV H (fun _ => 0) (fun _ => 0)
    (fun i j => by simpa using hH i j)
  simpa using h

/-- An integral power-reduction certificate transfers every pairwise
collision depth to an arbitrary-exponent generalized alternant. -/
theorem certificate_alternant_depth (p m : ℕ) [Fact p.Prime]
    (x : Fin m → ℚ[X]) (e : Fin m → ℕ)
    (H : Matrix (Fin m) (Fin m) ℚ[X]) (r : Fin m → Fin m → ℚ)
    (hH : ∀ i j, Apery.GV p (H i j) 0)
    (hcert : ∀ i j, x i ^ e j = ∑ k : Fin m, x i ^ k.val * H k j)
    (hcollision : ∀ i j, i < j → Apery.GV p (x j - x i) (r i j)) :
    Apery.GV p (alternant m x e)
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  rw [certificate_factor m x e H hcert]
  have hv := HighDetSquare.vandermonde_depth p m x r hcollision
  have hh := certificate_det_integral p m H hH
  simpa using hv.mul hh

/-- For a consecutive block of powers beginning at s, each row contributes
its own s-th power, and the remaining determinant is Vandermonde. -/
theorem shifted_factor {R : Type*} [CommRing R]
    (m s : ℕ) (x : Fin m → R) :
    alternant m x (fun j => s + j.val) =
      (∏ i : Fin m, x i ^ s) * (Matrix.vandermonde x).det := by
  have hm : Matrix.of (fun i j => x i ^ (s + j.val)) =
      Matrix.of (fun i j => x i ^ s * (Matrix.vandermonde x) i j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, pow_add]
  rw [alternant, hm, Matrix.det_mul_column]

/-- The complete Vandermonde product divides a shifted consecutive-power
integer alternant with no certificate hypothesis. -/
theorem integer_shifted_product_dvd (m s : ℕ) (x : Fin m → ℤ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x j - x i)) ∣
      alternant m x (fun j => s + j.val) := by
  refine ⟨∏ i : Fin m, x i ^ s, ?_⟩
  rw [shifted_factor m s x, Matrix.det_vandermonde]
  ring

/-- The full pairwise collision depth for shifted consecutive powers,
including explicitly supplied lower depths for the shifted row factors. -/
theorem shifted_depth (p m s : ℕ) [Fact p.Prime]
    (x : Fin m → ℚ[X]) (r : Fin m → Fin m → ℚ) (rowDepth : Fin m → ℚ)
    (hrows : ∀ i, Apery.GV p (x i ^ s) (rowDepth i))
    (hcollision : ∀ i j, i < j → Apery.GV p (x j - x i) (r i j)) :
    Apery.GV p (alternant m x (fun j => s + j.val))
      ((∑ i, rowDepth i) + ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  have hr : Apery.GV p (∏ i, x i ^ s) (∑ i, rowDepth i) := by
    apply Apery.GV.prod Finset.univ
    intro i hi
    exact hrows i
  have hv := HighDetSquare.vandermonde_depth p m x r hcollision
  rw [shifted_factor]
  exact hr.mul hv

end
end KTheta.FifthHighVandermonde
