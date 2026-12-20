import FRONTIER_PRIME.SplittingCriterion
import FRONTIER_PRIME.SplittingCriterion.Degree

/-! Plug the two base-degree estimates and the field criterion into the
existing reduction. The two remaining field estimates and the uniform
count stay explicit. -/

namespace FrontierPrime
open ES
set_option autoImplicit false

theorem FRONTIER_PRIME_BASE_DEGREE {m : ℕ} (hm : 0 < m) :
    m * m.totient ≤ 2 * degreeK m 1 ∧ degreeK m 1 ≤ m * m.totient :=
  SC.base_degree hm

/-- The extension by the n-th roots of unity has the full relative degree. -/
def DegreeFactorization : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    degreeK m n = degreeK m 1 * n.totient

/-- A single discriminant constant must work over the full field family. -/
def DiscriminantBound : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n →
    Nat.Coprime n m →
      logDiscK m n ≤ A * (degreeK m n : ℝ) * Real.log (2 * (m : ℝ) * (n : ℝ))

theorem FRONTIER_PRIME_FIELD_BOUNDS (fac : DegreeFactorization)
    (disc : DiscriminantBound) : FieldBounds where
  lower := fun m hm _ => (SC.base_degree (m := m) (by omega)).1
  upper := by
    intro m hm _
    have h := (SC.base_degree (m := m) (by omega)).2
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul_left m (Nat.totient_le m))
  factor := fac
  disc := disc

theorem FRONTIER_PRIME_EFFECTIVE_OF_EXTENSION (fac : DegreeFactorization)
    (disc : DiscriminantBound) (count : UniformChebotarev) : EffectiveSplitting :=
  FRONTIER_PRIME_EFFECTIVE_SPLITTING (FRONTIER_PRIME_FIELD_BOUNDS fac disc)
    FRONTIER_PRIME_SPLITTING_CRITERION count

theorem FRONTIER_PRIME_OF_EXTENSION (fac : DegreeFactorization)
    (disc : DiscriminantBound) (count : UniformChebotarev) : RequestedStatements :=
  FRONTIER_PRIME_REDUCED (FRONTIER_PRIME_EFFECTIVE_OF_EXTENSION fac disc count)

theorem FRONTIER_PRIME_TAIL_OF_EXTENSION (fac : DegreeFactorization)
    (disc : DiscriminantBound) (count : UniformChebotarev)
    (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_CX (FRONTIER_PRIME_EFFECTIVE_OF_EXTENSION fac disc count) hGRH

end FrontierPrime
