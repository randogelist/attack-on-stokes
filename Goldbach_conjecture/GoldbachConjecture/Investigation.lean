import GoldbachConjecture.FiniteCore
import GoldbachConjecture.RawPrimeEstimate

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.Investigation

open FiniteCore

/-- Temporary admission of the finite B-Tier identity; not a positivity axiom. -/
axiom parityEnergyIdentity : ParityEnergyIdentity

/-- The receiving theorem, conditional only on the finite identity and actual gap. -/
theorem pair_of_parityGap {N : ℕ} [NeZero N]
    (hN : 4 ≤ N) (he : 2 ∣ N) (hgap : 0 < parityGap N) :
    HasPrimePair N := by
  have hid := parityEnergyIdentity N hN he
  rw [mul_sub] at hid
  unfold parityGap at hgap
  have hp : 0 < (N.totient : ℝ) * weightedCount N := by linarith
  apply pair_of_weightedCount_pos
  by_contra hn
  have hnonneg : 0 ≤ (N.totient : ℝ) := by positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hnonneg
    (le_of_not_gt hn))) hp

def BaseBelow (X : ℕ) : Prop :=
  ∀ N : ℕ, 4 ≤ N → 2 ∣ N → N < X → HasPrimePair N

def TailParityGap (X : ℕ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 4 ≤ N → 2 ∣ N → X ≤ N →
    0 < parityGap N

/-- Proposed sufficient quantitative condition; no inhabitant is asserted. -/
def UniformLinearGap (X : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → 2 ∣ N → X ≤ N →
      c * (N.totient : ℝ) * (N : ℝ) ≤ parityGap N

def PublishedFiniteBase : Prop :=
  ∀ N : ℕ, 4 ≤ N → 2 ∣ N → N ≤ 4000000000000000000 → HasPrimePair N

/-- Neither the finite base nor tail gap is admitted by this module. -/
theorem strongGoldbach_of_finiteBase_and_tail (X : ℕ)
    (hbase : BaseBelow X) (htail : TailParityGap X) : StrongGoldbach := by
  intro N hN he
  by_cases hx : N < X
  · exact hbase N hN he hx
  · letI : NeZero N := ⟨by omega⟩
    exact pair_of_parityGap hN he (htail N hN he (le_of_not_gt hx))

end GoldbachConjecture.Investigation
