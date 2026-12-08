import FactorExtremaPrimeSupport
import Mathlib.Tactic

/-!
# Tropical product laws for prime coatoms

Prime-support atoms evolve under multiplication by `min` and `max`.  Their
complementary coatoms evolve by the dual scaled operations:

  maxProperFactor (a*b)
    = max (b * maxProperFactor a) (a * maxProperFactor b)

  leastPrimeCoatom (a*b)
    = min (b * leastPrimeCoatom a) (a * leastPrimeCoatom b).

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace CoatomLaws

/-- The factor obtained by dividing `a*b` by a divisor of `a`. -/
theorem mul_div_factor_left {a b p : ℕ} (hp : p ∣ a) :
    a * b / p = b * (a / p) := by
  calc
    a * b / p = b * a / p := by rw [Nat.mul_comm]
    _ = b * (a / p) := Nat.mul_div_assoc b hp

/-- Comparison of scaled complementary factors under an ordered pair of
divisors. -/
theorem scaled_complement_le {a b p q : ℕ}
    (hp : p ∣ a) (hq : q ∣ b) (hpq : p ≤ q) (hp_pos : 0 < p) :
    a * (b / q) ≤ b * (a / p) := by
  rw [← mul_div_factor_left hp]
  apply (Nat.le_div_iff_mul_le hp_pos).2
  have hquot : (b / q) * p ≤ b := by
    calc
      (b / q) * p ≤ (b / q) * q :=
        Nat.mul_le_mul_left (b / q) hpq
      _ = b := Nat.div_mul_cancel hq
  calc
    a * (b / q) * p = a * ((b / q) * p) := by ac_rfl
    _ ≤ a * b := Nat.mul_le_mul_left a hquot

/-- Greatest proper divisor obeys a scaled tropical maximum law. -/
theorem MAX_PROPER_FACTOR_MUL_EQ_SCALED_MAX {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) :
    maxProperFactor (a * b) =
      max (b * maxProperFactor a) (a * maxProperFactor b) := by
  by_cases h : a.minFac ≤ b.minFac
  · have hmin : min a.minFac b.minFac = a.minFac := min_eq_left h
    have hmain : maxProperFactor (a * b) = b * maxProperFactor a := by
      unfold maxProperFactor
      rw [PrimeSupport.MINFAC_MUL_EQ_MIN ha hb, hmin]
      exact mul_div_factor_left (Nat.minFac_dvd a)
    rw [hmain, max_eq_left]
    exact scaled_complement_le
      (Nat.minFac_dvd a) (Nat.minFac_dvd b) h (Nat.minFac_pos a)
  · have hba : b.minFac ≤ a.minFac := Nat.le_of_not_ge h
    have hmin : min a.minFac b.minFac = b.minFac := min_eq_right hba
    have hmain : maxProperFactor (a * b) = a * maxProperFactor b := by
      unfold maxProperFactor
      rw [PrimeSupport.MINFAC_MUL_EQ_MIN ha hb, hmin]
      exact Nat.mul_div_assoc a (Nat.minFac_dvd b)
    rw [hmain, max_eq_right]
    exact scaled_complement_le
      (Nat.minFac_dvd b) (Nat.minFac_dvd a) hba (Nat.minFac_pos b)

/-- Least prime coatom obeys a scaled tropical minimum law. -/
theorem LEAST_PRIME_COATOM_MUL_EQ_SCALED_MIN {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) :
    leastPrimeCoatom (a * b) =
      min (b * leastPrimeCoatom a) (a * leastPrimeCoatom b) := by
  by_cases h : maxPrimeFactor a ≤ maxPrimeFactor b
  · have hmax : max (maxPrimeFactor a) (maxPrimeFactor b) =
        maxPrimeFactor b := max_eq_right h
    have hmain : leastPrimeCoatom (a * b) =
        a * leastPrimeCoatom b := by
      unfold leastPrimeCoatom
      rw [PrimeSupport.MAX_PRIME_FACTOR_MUL_EQ_MAX ha hb, hmax]
      exact Nat.mul_div_assoc a (maxPrimeFactor_dvd hb)
    rw [hmain, min_eq_right]
    exact scaled_complement_le
      (maxPrimeFactor_dvd ha) (maxPrimeFactor_dvd hb) h
      (maxPrimeFactor_prime ha).pos
  · have hba : maxPrimeFactor b ≤ maxPrimeFactor a := Nat.le_of_not_ge h
    have hmax : max (maxPrimeFactor a) (maxPrimeFactor b) =
        maxPrimeFactor a := max_eq_left hba
    have hmain : leastPrimeCoatom (a * b) =
        b * leastPrimeCoatom a := by
      unfold leastPrimeCoatom
      rw [PrimeSupport.MAX_PRIME_FACTOR_MUL_EQ_MAX ha hb, hmax]
      exact mul_div_factor_left (maxPrimeFactor_dvd ha)
    rw [hmain, min_eq_left]
    exact scaled_complement_le
      (maxPrimeFactor_dvd hb) (maxPrimeFactor_dvd ha) hba
      (maxPrimeFactor_prime hb).pos

/-- Bundled four-corner product laws. -/
def TropicalCoatomLaws : Prop :=
  (∀ a b, 1 < a → 1 < b →
    maxProperFactor (a * b) =
      max (b * maxProperFactor a) (a * maxProperFactor b)) ∧
  (∀ a b, 1 < a → 1 < b →
    leastPrimeCoatom (a * b) =
      min (b * leastPrimeCoatom a) (a * leastPrimeCoatom b))

/-- Universal coatom product package. -/
theorem TROPICAL_COATOM_LAWS : TropicalCoatomLaws := by
  constructor
  · intro a b ha hb
    exact MAX_PROPER_FACTOR_MUL_EQ_SCALED_MAX ha hb
  · intro a b ha hb
    exact LEAST_PRIME_COATOM_MUL_EQ_SCALED_MIN ha hb

end CoatomLaws
end FactorExtrema
