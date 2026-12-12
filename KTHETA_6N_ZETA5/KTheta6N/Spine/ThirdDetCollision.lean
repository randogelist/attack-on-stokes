import KTheta6N.Spine.DetRankExpansion
import KTheta6N.Spine.HighDetSquare
import KTheta6N.Spine.NextHigh
import KTheta6N.Spine.MHigh

/-!
# Arbitrary-size collision divisibility

This candidate proves a single collision factor for a determinant of any
size, and two factors for a product of two such determinants. The hypotheses
refer to explicit row congruences. In particular, this does not assert the
full Vandermonde product or the high-prime budget for the frozen pencil.
The module requires the external Lean build and theorem-level axiom audit.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.ThirdDetCollision
noncomputable section

/-- If two rows are congruent modulo p, an integer determinant is divisible
by p. No nonzero determinant assumption is required. -/
theorem dvd_det_of_rows_congruent (p m : ℕ) [Fact p.Prime]
    (A : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) (hij : i ≠ j)
    (hrow : ∀ k, (p : ℤ) ∣ A i k - A j k) :
    (p : ℤ) ∣ A.det := by
  have heq : (A.map (Int.castRingHom (ZMod p))) i =
      (A.map (Int.castRingHom (ZMod p))) j := by
    funext k
    change (A i k : ZMod p) = (A j k : ZMod p)
    exact (Apery.zmod_eq_iff_dvd (p := p)).mpr (hrow k)
  have hzero : ((A.det : ℤ) : ZMod p) = 0 := by
    calc
      ((A.det : ℤ) : ZMod p) =
          (A.map (Int.castRingHom (ZMod p))).det :=
        (Int.castRingHom (ZMod p)).map_det A
      _ = 0 := Matrix.det_zero_of_row_eq hij heq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mp hzero

/-- The corresponding depth statement, for the exact integer determinant
embedded as a constant polynomial over the coefficient ring of the pencil. -/
theorem constant_det_depth_of_rows_congruent (p m : ℕ) [Fact p.Prime]
    (A : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) (hij : i ≠ j)
    (hrow : ∀ k, (p : ℤ) ∣ A i k - A j k) :
    Apery.GV p (C ((A.det : ℤ) : ℚ)) 1 := by
  exact Apery.GV.C (Apery.VG_int_one (p := p)
    (dvd_det_of_rows_congruent p m A i j hij hrow))

/-- A generalized alternant with arbitrary natural column exponents. -/
def alternant (m : ℕ) (x : Fin m → ℤ) (e : Fin m → ℕ) : ℤ :=
  (Matrix.of fun i j => x i ^ e j).det

/-- A collision of any two integer nodes gives one modulus factor even when
the exponents are nonconsecutive and the alternant has arbitrary size. -/
theorem dvd_alternant_of_collision (p m : ℕ) [Fact p.Prime]
    (x : Fin m → ℤ) (e : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (hcollision : (p : ℤ) ∣ x i - x j) :
    (p : ℤ) ∣ alternant m x e := by
  apply dvd_det_of_rows_congruent p m
    (Matrix.of fun i j => x i ^ e j) i j hij
  intro k
  change (p : ℤ) ∣ x i ^ e k - x j ^ e k
  exact NextStage.High.dvd_pow_sub_pow_of_dvd_sub (p : ℤ) (x i) (x j)
    hcollision (e k)

/-- Two arbitrary-size alternants with one collision each contribute p².
The sizes, nodes, exponents and colliding rows may be different. -/
theorem sq_dvd_alternant_product (p m r : ℕ) [Fact p.Prime]
    (x : Fin m → ℤ) (e : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (y : Fin r → ℤ) (f : Fin r → ℕ) (k l : Fin r) (hkl : k ≠ l)
    (hx : (p : ℤ) ∣ x i - x j) (hy : (p : ℤ) ∣ y k - y l) :
    (p : ℤ)^2 ∣ alternant m x e * alternant r y f := by
  rcases dvd_alternant_of_collision p m x e i j hij hx with ⟨a, ha⟩
  rcases dvd_alternant_of_collision p r y f k l hkl hy with ⟨b, hb⟩
  refine ⟨a*b, ?_⟩
  rw [ha, hb]
  ring

/-- Integer lift of the actual KTheta node. -/
def nodeInt (a : ℕ) : ℤ := -((a : ℤ)^2)

/-- The integer lift maps to the actual rational node used by the pencil. -/
theorem nodeInt_cast (a : ℕ) : (nodeInt a : ℚ) = Family.node a := by
  simp [nodeInt, Family.node]

/-- For actual pole labels, a congruence of the integer node lifts gives a
factor of p in any generalized power alternant of those nodes. -/
theorem actual_node_alternant_dvd (p m : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (e : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (hcollision : (p : ℤ) ∣ nodeInt (a i) - nodeInt (a j)) :
    (p : ℤ) ∣ alternant m (fun t => nodeInt (a t)) e := by
  exact dvd_alternant_of_collision p m _ e i j hij hcollision

/-- The integer alternant casts to the determinant formed with the actual
rational pole nodes, with exactly the same row labels and exponents. -/
theorem actual_node_alternant_cast (m : ℕ)
    (a : Fin m → ℕ) (e : Fin m → ℕ) :
    (alternant m (fun t => nodeInt (a t)) e : ℚ) =
      (Matrix.of fun i j => Family.node (a i) ^ e j).det := by
  change (Int.castRingHom ℚ)
    ((Matrix.of fun i j => nodeInt (a i) ^ e j).det) = _
  rw [(Int.castRingHom ℚ).map_det]
  congr 1
  ext i j
  change ((nodeInt (a i) ^ e j : ℤ) : ℚ) = Family.node (a i) ^ e j
  rw [Int.cast_pow, nodeInt_cast]

/-- The resulting collision depth for a constant polynomial whose
coefficient is the actual rational generalized alternant. -/
theorem actual_node_alternant_depth (p m : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (e : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (hcollision : (p : ℤ) ∣ nodeInt (a i) - nodeInt (a j)) :
    Apery.GV p (C ((Matrix.of fun i j => Family.node (a i) ^ e j).det)) 1 := by
  rw [← actual_node_alternant_cast]
  exact Apery.GV.C (Apery.VG_int_one (p := p)
    (actual_node_alternant_dvd p m a e i j hij hcollision))

/-- The product of two actual-node generalized alternants has depth at least
two when each determinant has a colliding pair. -/
theorem actual_node_alternant_product_depth (p m r : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (e : Fin m → ℕ) (i j : Fin m) (hij : i ≠ j)
    (b : Fin r → ℕ) (f : Fin r → ℕ) (k l : Fin r) (hkl : k ≠ l)
    (ha : (p : ℤ) ∣ nodeInt (a i) - nodeInt (a j))
    (hb : (p : ℤ) ∣ nodeInt (b k) - nodeInt (b l)) :
    Apery.GV p
      (C ((Matrix.of fun i j => Family.node (a i) ^ e j).det) *
       C ((Matrix.of fun i j => Family.node (b i) ^ f j).det)) 2 := by
  have h1 := actual_node_alternant_depth p m a e i j hij ha
  have h2 := actual_node_alternant_depth p r b f k l hkl hb
  have h12 : (1 : ℚ) + 1 = 2 := by norm_num
  rw [← h12]
  exact h1.mul h2

end
end KTheta.ThirdDetCollision
