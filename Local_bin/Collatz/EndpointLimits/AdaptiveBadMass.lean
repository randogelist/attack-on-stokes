import InitialValuation

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

noncomputable section

namespace AdaptiveEndpoint
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace BadMassDyadic
open WeightDyadic

def badWeight (n : Nat) : Real :=
  if ConditionalClosure.Bad n then rawWeight n else 0

theorem badWeight_nonneg (n : Nat) : 0 ≤ badWeight n := by
  unfold badWeight
  split_ifs
  · exact rawWeight_nonneg n
  · exact le_rfl

theorem badWeight_double (n : Nat) (hn : 0 < n) :
    badWeight (2 * n) = badWeight n / 2 := by
  unfold badWeight
  rw [bad_double n]
  split_ifs
  · exact rawWeight_double n hn
  · ring

theorem prefix_badWeight (X : Nat) :
    weightPrefix badWeight X = ConditionalClosure.logWeight ConditionalClosure.Bad X := by
  unfold ConditionalClosure.logWeight
  rw [ConditionalClosure.NaturalLogBridge.sum_positive_eq_sum_range]
  rfl

end BadMassDyadic

/-- Harmonic weight of bad odd starts, without changing the source measure. -/
def oddBadWeight (X : Nat) : Real :=
  ∑ u ∈ starts X, if ConditionalClosure.Bad u then rawWeight u else 0

def oddBadMass (X : Nat) : Real := oddBadWeight X / W X

theorem oddBadWeight_nonneg (X : Nat) : 0 ≤ oddBadWeight X := by
  exact WeightDyadic.oddPrefix_nonneg BadMassDyadic.badWeight
    (fun n _ => BadMassDyadic.badWeight_nonneg n) X

theorem oddBadMass_nonneg (X : Nat) : 0 ≤ oddBadMass X :=
  div_nonneg (oddBadWeight_nonneg X) (by
    unfold W
    exact Finset.sum_nonneg (fun n _ => rawWeight_nonneg n))

/-- Every positive integer is accounted for through repeated halving.
This bound is unconditional and concerns the original harmonic weights. -/
theorem logWeight_bad_le_twice_odd (X : Nat) :
    ConditionalClosure.logWeight ConditionalClosure.Bad X ≤ 2 * oddBadWeight X := by
  have h := WeightDyadic.prefix_le_twice_oddPrefix BadMassDyadic.badWeight
    (fun n _ => BadMassDyadic.badWeight_nonneg n)
    BadMassDyadic.badWeight_double X
  simpa only [BadMassDyadic.prefix_badWeight, WeightDyadic.oddPrefix,
    BadMassDyadic.badWeight, oddBadWeight] using h

theorem bad_logMass_le_twice_odd {X : Nat} (hX : 0 < X) :
    ConditionalClosure.logMass ConditionalClosure.Bad X ≤ 2 * oddBadMass X := by
  have hW := W_pos hX
  have hH := ConditionalClosure.NaturalLogBridge.harmonic_pos
    (show 1 ≤ X by omega)
  have ho := logWeight_bad_le_twice_odd X
  have hWH := W_le_harmonic X
  have hO := oddBadWeight_nonneg X
  change ConditionalClosure.logWeight ConditionalClosure.Bad X /
    ConditionalClosure.harmonic X ≤ 2 * (oddBadWeight X / W X)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hH hW).mpr
  have hmul := mul_le_mul_of_nonneg_left hWH
    (show 0 ≤ 2 * oddBadWeight X by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right ho (le_of_lt hW)
  nlinarith

end AdaptiveEndpoint
