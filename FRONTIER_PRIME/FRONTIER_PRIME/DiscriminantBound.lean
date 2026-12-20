import FRONTIER_PRIME.DegreeFactorization
import FRONTIER_PRIME.DiscriminantBound.Log

/-!
# An explicit discriminant bound for the joint splitting fields

The arithmetic estimates hold for all positive parameters. The original
sieve interface is obtained by specialization. The effective count for
completely split primes remains a separate analytic hypothesis.
-/

namespace FrontierPrime
open ES
set_option autoImplicit false

theorem FRONTIER_PRIME_ABSOLUTE_DISCRIMINANT {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |(NumberField.discr (KField m n) : ℝ)| ≤
      ((4 : ℝ) * (degreeK m n : ℝ)) ^ degreeK m n :=
  DB.absolute_discr hm hn

theorem FRONTIER_PRIME_LOG_DISCRIMINANT_DEGREE {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    logDiscK m n ≤ (degreeK m n : ℝ) * Real.log (4 * (degreeK m n : ℝ)) :=
  DB.log_discr_degree hm hn

theorem FRONTIER_PRIME_DISCRIMINANT_UNIFORM {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    logDiscK m n ≤ 2 * (degreeK m n : ℝ) * Real.log (2 * (m : ℝ) * (n : ℝ)) :=
  DB.log_discr_uniform hm hn

theorem FRONTIER_PRIME_DISCRIMINANT_BOUND : DiscriminantBound := by
  refine ⟨2, by norm_num, ?_⟩
  intro m n hm _ hn _ _
  exact FRONTIER_PRIME_DISCRIMINANT_UNIFORM (m := m) (n := n) (by omega) hn

theorem FRONTIER_PRIME_FIELD_BOUNDS_UNCONDITIONAL : FieldBounds :=
  FRONTIER_PRIME_FIELD_BOUNDS_OF_DISCRIMINANT FRONTIER_PRIME_DISCRIMINANT_BOUND

theorem FRONTIER_PRIME_EFFECTIVE_OF_UNIFORM_CHEBOTAREV
    (count : UniformChebotarev) : EffectiveSplitting :=
  FRONTIER_PRIME_EFFECTIVE_OF_DISCRIMINANT FRONTIER_PRIME_DISCRIMINANT_BOUND count

theorem FRONTIER_PRIME_OF_UNIFORM_CHEBOTAREV
    (count : UniformChebotarev) : RequestedStatements :=
  FRONTIER_PRIME_OF_DISCRIMINANT FRONTIER_PRIME_DISCRIMINANT_BOUND count

theorem FRONTIER_PRIME_TAIL_OF_UNIFORM_CHEBOTAREV
    (count : UniformChebotarev) (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_DISCRIMINANT FRONTIER_PRIME_DISCRIMINANT_BOUND count hGRH

end FrontierPrime
