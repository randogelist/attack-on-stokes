import FRONTIER_PRIME.BaseDegree
import FRONTIER_PRIME.DegreeFactorization.Tower

/-!
# Cyclotomic degree factorization for the Kummer fields

The arithmetic theorem has only positivity and coprimality hypotheses.
The original interface follows by specialization. The discriminant bound
and the uniform analytic estimate remain separate premises of the tail.
-/

namespace FrontierPrime
open ES
set_option autoImplicit false

theorem FRONTIER_PRIME_DEGREE_COPRIME {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : Nat.Coprime n m) : degreeK m n = degreeK m 1 * n.totient :=
  DF.degree_coprime hm hn hc

theorem FRONTIER_PRIME_DEGREE_FACTORIZATION : DegreeFactorization := by
  intro m n hm _ hn _ hc
  exact FRONTIER_PRIME_DEGREE_COPRIME (m := m) (n := n) (by omega) hn hc

/-- Two-sided bounds in the combined conductor, in integral form. -/
theorem FRONTIER_PRIME_JOINT_DEGREE {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : Nat.Coprime n m) :
    m * (m * n).totient ≤ 2 * degreeK m n ∧ degreeK m n ≤ m * (m * n).totient := by
  obtain ⟨hl,hu⟩ := FRONTIER_PRIME_BASE_DEGREE hm
  rw [FRONTIER_PRIME_DEGREE_COPRIME hm hn hc, Nat.totient_mul hc.symm,
    ← Nat.mul_assoc m m.totient, ← Nat.mul_assoc 2 (degreeK m 1)]
  exact ⟨Nat.mul_le_mul_right _ hl, Nat.mul_le_mul_right _ hu⟩

theorem FRONTIER_PRIME_FIELD_BOUNDS_OF_DISCRIMINANT
    (disc : DiscriminantBound) : FieldBounds :=
  FRONTIER_PRIME_FIELD_BOUNDS FRONTIER_PRIME_DEGREE_FACTORIZATION disc

theorem FRONTIER_PRIME_EFFECTIVE_OF_DISCRIMINANT (disc : DiscriminantBound)
    (count : UniformChebotarev) : EffectiveSplitting :=
  FRONTIER_PRIME_EFFECTIVE_OF_EXTENSION FRONTIER_PRIME_DEGREE_FACTORIZATION disc count

theorem FRONTIER_PRIME_OF_DISCRIMINANT (disc : DiscriminantBound)
    (count : UniformChebotarev) : RequestedStatements :=
  FRONTIER_PRIME_OF_EXTENSION FRONTIER_PRIME_DEGREE_FACTORIZATION disc count

theorem FRONTIER_PRIME_TAIL_OF_DISCRIMINANT (disc : DiscriminantBound)
    (count : UniformChebotarev) (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_EXTENSION FRONTIER_PRIME_DEGREE_FACTORIZATION disc count hGRH

end FrontierPrime
