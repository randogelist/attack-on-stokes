import FactorExtremaExponentBox
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

/-!
# Divisor lattice coordinates

The divisor/exponent equivalence is strengthened here to an exact relation
isomorphism: divisibility on divisors corresponds to pointwise order on
bounded exponent vectors.  GCD and LCM become coordinatewise infimum and
supremum, while complementation remains reflection from the top factorization
vector.

This is the bundled finite product-of-chains geometry underlying the factor
extrema package.  It is universal and example-free.

Prepared source is not a native work pass or final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace DivisorLattice

abbrev Divisor (n : ℕ) := DivisorComplement.Divisor n
abbrev Point (n : ℕ) := ExponentBox.Point n

/-- The divisor equivalence as a relation isomorphism from divisibility to
coordinatewise order. -/
def divisorDvdRelIsoExponentBox {n : ℕ} (hn : n ≠ 0) :
    RelIso
      (fun d e : Divisor n => d.1 ∣ e.1)
      (fun f g : Point n => f ≤ g) where
  toEquiv := ExponentBox.divisorEquivExponentBox hn
  map_rel_iff' := by
    intro d e
    exact (ExponentBox.divisor_dvd_iff_coordinate_le hn d e).symm

/-- GCD as a divisor of the fixed ambient integer. -/
def gcdDivisor {n : ℕ} (hn : n ≠ 0) (d e : Divisor n) : Divisor n :=
  ⟨Nat.gcd d.1 e.1,
    Nat.mem_divisors.mpr
      ⟨(Nat.gcd_dvd_left d.1 e.1).trans
        (Nat.dvd_of_mem_divisors d.2), hn⟩⟩

/-- LCM as a divisor of the fixed ambient integer. -/
def lcmDivisor {n : ℕ} (hn : n ≠ 0) (d e : Divisor n) : Divisor n :=
  ⟨Nat.lcm d.1 e.1,
    Nat.mem_divisors.mpr
      ⟨Nat.lcm_dvd
        (Nat.dvd_of_mem_divisors d.2)
        (Nat.dvd_of_mem_divisors e.2), hn⟩⟩

@[simp] theorem gcdDivisor_val {n : ℕ} (hn : n ≠ 0)
    (d e : Divisor n) :
    (gcdDivisor hn d e : ℕ) = Nat.gcd d.1 e.1 :=
  rfl

@[simp] theorem lcmDivisor_val {n : ℕ} (hn : n ≠ 0)
    (d e : Divisor n) :
    (lcmDivisor hn d e : ℕ) = Nat.lcm d.1 e.1 :=
  rfl

/-- GCD is coordinatewise infimum in the exponent box. -/
theorem gcd_coordinate {n : ℕ} (hn : n ≠ 0)
    (d e : Divisor n) :
    (ExponentBox.divisorEquivExponentBox hn (gcdDivisor hn d e)).1 =
      (ExponentBox.divisorEquivExponentBox hn d).1 ⊓
        (ExponentBox.divisorEquivExponentBox hn e).1 := by
  change (Nat.gcd d.1 e.1).factorization =
    d.1.factorization ⊓ e.1.factorization
  exact Nat.factorization_gcd
    (Nat.pos_of_mem_divisors d.2).ne'
    (Nat.pos_of_mem_divisors e.2).ne'

/-- LCM is coordinatewise supremum in the exponent box. -/
theorem lcm_coordinate {n : ℕ} (hn : n ≠ 0)
    (d e : Divisor n) :
    (ExponentBox.divisorEquivExponentBox hn (lcmDivisor hn d e)).1 =
      (ExponentBox.divisorEquivExponentBox hn d).1 ⊔
        (ExponentBox.divisorEquivExponentBox hn e).1 := by
  change (Nat.lcm d.1 e.1).factorization =
    d.1.factorization ⊔ e.1.factorization
  exact Nat.factorization_lcm
    (Nat.pos_of_mem_divisors d.2).ne'
    (Nat.pos_of_mem_divisors e.2).ne'

/-- The bottom divisor corresponds to the zero exponent vector. -/
theorem one_coordinate {n : ℕ} (hn : n ≠ 0) :
    (ExponentBox.divisorEquivExponentBox hn
      ⟨1, Nat.one_mem_divisors.mpr hn⟩).1 = 0 := by
  simp [ExponentBox.divisorEquivExponentBox]

/-- The top divisor corresponds to the full factorization vector. -/
theorem self_coordinate {n : ℕ} (hn : n ≠ 0) :
    (ExponentBox.divisorEquivExponentBox hn
      ⟨n, Nat.mem_divisors_self n hn⟩).1 = n.factorization := by
  rfl

/-- Divisor complementation is the coordinate anti-involution
`f ↦ n.factorization - f`. -/
theorem complement_coordinate {n : ℕ} (hn : n ≠ 0)
    (d : Divisor n) :
    (ExponentBox.divisorEquivExponentBox hn
      (DivisorComplement.complement hn d)).1 =
        n.factorization -
          (ExponentBox.divisorEquivExponentBox hn d).1 :=
  ExponentBox.complement_coordinate hn d

/-- Bundled lattice-coordinate structure. -/
def DivisorLatticeCoordinateStructure (n : ℕ) : Prop :=
  ∃ hn : n ≠ 0,
    (∀ d e : Divisor n,
      d.1 ∣ e.1 ↔
        (ExponentBox.divisorEquivExponentBox hn d).1 ≤
          (ExponentBox.divisorEquivExponentBox hn e).1) ∧
    (∀ d e : Divisor n,
      (ExponentBox.divisorEquivExponentBox hn
        (gcdDivisor hn d e)).1 =
          (ExponentBox.divisorEquivExponentBox hn d).1 ⊓
            (ExponentBox.divisorEquivExponentBox hn e).1) ∧
    (∀ d e : Divisor n,
      (ExponentBox.divisorEquivExponentBox hn
        (lcmDivisor hn d e)).1 =
          (ExponentBox.divisorEquivExponentBox hn d).1 ⊔
            (ExponentBox.divisorEquivExponentBox hn e).1) ∧
    (∀ d : Divisor n,
      (ExponentBox.divisorEquivExponentBox hn
        (DivisorComplement.complement hn d)).1 =
          n.factorization -
            (ExponentBox.divisorEquivExponentBox hn d).1)

/-- Every positive integer has the exact divisor-lattice coordinate package. -/
theorem DIVISOR_LATTICE_COORDINATE_STRUCTURE {n : ℕ} (hn : 0 < n) :
    DivisorLatticeCoordinateStructure n := by
  refine ⟨hn.ne', ?_, ?_, ?_, ?_⟩
  · intro d e
    exact ExponentBox.divisor_dvd_iff_coordinate_le hn.ne' d e
  · intro d e
    exact gcd_coordinate hn.ne' d e
  · intro d e
    exact lcm_coordinate hn.ne' d e
  · intro d
    exact complement_coordinate hn.ne' d

end DivisorLattice
end FactorExtrema
