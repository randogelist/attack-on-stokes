import DivisorComplement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Tactic

/-!
# Divisors as a finite exponent box

For a nonzero natural number `n`, every divisor is represented uniquely by an
exponent vector bounded pointwise by `n.factorization`.  This is the exact
formal version of the product-of-chains model

  D(n) ≃ ∏_{p ∣ n} {0, ..., v_p(n)}.

The implementation uses the finite Finsupp interval below
`n.factorization`; coordinates outside prime support are forced to zero.
Divisibility becomes pointwise order and divisor complementation becomes
coordinate subtraction from the top vector.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace FactorExtrema
namespace ExponentBox

/-- The finite exponent box below the factorization vector of `n`. -/
abbrev Point (n : ℕ) := {f : ℕ →₀ ℕ // f ≤ n.factorization}

/-- Every divisor has its unique bounded prime-exponent vector. -/
def divisorEquivExponentBox {n : ℕ} (hn : n ≠ 0) :
    DivisorComplement.Divisor n ≃ Point n where
  toFun d :=
    ⟨d.1.factorization,
      (Nat.factorization_le_iff_dvd
        (Nat.pos_of_mem_divisors d.2).ne' hn).2
        (Nat.dvd_of_mem_divisors d.2)⟩
  invFun f :=
    ⟨f.1.prod (· ^ ·),
      Nat.mem_divisors.mpr
        ⟨Nat.prod_pow_dvd_of_le_factorization f.2, hn⟩⟩
  left_inv d := by
    apply Subtype.ext
    exact Nat.prod_factorization_pow_eq_self
      (Nat.pos_of_mem_divisors d.2).ne'
  right_inv f := by
    apply Subtype.ext
    exact Nat.factorization_prod_pow_eq_self_of_le_factorization f.2

@[simp]
theorem divisorEquivExponentBox_apply {n : ℕ} (hn : n ≠ 0)
    (d : DivisorComplement.Divisor n) :
    (divisorEquivExponentBox hn d).1 = d.1.factorization :=
  rfl

@[simp]
theorem divisorEquivExponentBox_symm_apply {n : ℕ} (hn : n ≠ 0)
    (f : Point n) :
    ((divisorEquivExponentBox hn).symm f : ℕ) = f.1.prod (· ^ ·) :=
  rfl

/-- Each coordinate lies in the chain from zero to the corresponding
multiplicity in `n`. -/
theorem coordinate_le {n : ℕ} (f : Point n) (p : ℕ) :
    f.1 p ≤ n.factorization p :=
  f.2 p

/-- A bounded exponent vector has no support outside the prime support of
`n`. -/
theorem support_subset_primeFactors {n : ℕ} (f : Point n) :
    f.1.support ⊆ n.primeFactors := by
  simpa only [Nat.support_factorization] using Finsupp.support_mono f.2

/-- Divisibility is exactly coordinatewise order in the exponent box. -/
theorem divisor_dvd_iff_coordinate_le {n : ℕ} (hn : n ≠ 0)
    (d e : DivisorComplement.Divisor n) :
    d.1 ∣ e.1 ↔
      (divisorEquivExponentBox hn d).1 ≤
        (divisorEquivExponentBox hn e).1 := by
  change d.1 ∣ e.1 ↔ d.1.factorization ≤ e.1.factorization
  exact (Nat.factorization_le_iff_dvd
    (Nat.pos_of_mem_divisors d.2).ne'
    (Nat.pos_of_mem_divisors e.2).ne').symm

/-- Complementation is coordinate reflection in the exponent box. -/
theorem complement_coordinate {n : ℕ} (hn : n ≠ 0)
    (d : DivisorComplement.Divisor n) :
    (divisorEquivExponentBox hn (DivisorComplement.complement hn d)).1 =
      n.factorization - (divisorEquivExponentBox hn d).1 := by
  change (n / d.1).factorization = n.factorization - d.1.factorization
  exact Nat.factorization_div (Nat.dvd_of_mem_divisors d.2)

/-- The number of divisors is the product of the coordinate-chain lengths. -/
theorem DIVISOR_CARD_EQ_EXPONENT_BOX_PRODUCT {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hn,
    Finset.card_map, Finset.card_attach, Finsupp.card_Iic]
  simp only [Nat.support_factorization, Nat.card_Iic]

/-- The divisor set is a chain precisely when its prime support has at most one
coordinate.  This is the exponent-box formulation; the standard prime-power
criterion is supplied separately by the prime-support layer. -/
def OneCoordinateBox (n : ℕ) : Prop :=
  n.primeFactors.card ≤ 1

/-- One-coordinate exponent boxes are exactly prime powers for nontrivial
integers. -/
theorem ONE_COORDINATE_BOX_IFF_PRIME_POWER {n : ℕ} (hn : 1 < n) :
    OneCoordinateBox n ↔ IsPrimePow n := by
  unfold OneCoordinateBox
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  have hnonempty : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hcardpos : 0 < n.primeFactors.card := Finset.card_pos.mpr hnonempty
  omega

/-- Bundled exponent-box structure. -/
def DivisorExponentBoxStructure (n : ℕ) : Prop :=
  ∃ hn : n ≠ 0,
    (∀ d e : DivisorComplement.Divisor n,
      d.1 ∣ e.1 ↔
        (divisorEquivExponentBox hn d).1 ≤
          (divisorEquivExponentBox hn e).1) ∧
    (∀ d : DivisorComplement.Divisor n,
      (divisorEquivExponentBox hn
        (DivisorComplement.complement hn d)).1 =
          n.factorization - (divisorEquivExponentBox hn d).1) ∧
    n.divisors.card =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1)

/-- Every positive integer has the canonical exponent-box representation. -/
theorem DIVISOR_EXPONENT_BOX_STRUCTURE {n : ℕ} (hn : 0 < n) :
    DivisorExponentBoxStructure n := by
  refine ⟨hn.ne', ?_, ?_, DIVISOR_CARD_EQ_EXPONENT_BOX_PRODUCT hn.ne'⟩
  · intro d e
    exact divisor_dvd_iff_coordinate_le hn.ne' d e
  · intro d
    exact complement_coordinate hn.ne' d

end ExponentBox
end FactorExtrema
