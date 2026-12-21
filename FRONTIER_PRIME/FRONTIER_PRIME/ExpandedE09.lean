import FRONTIER_PRIME.Euler.TracePairs
import FRONTIER_PRIME.ExpandedAnalysis

/-! E09 uses the supplied continuation only. The tail receives the
Dedekind zero-location hypothesis through the earlier reduction. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E09_unconditional {m n : ℕ} (F : DedekindContinuation (KField m n)) :
    E09_HadamardProduct F :=
  E09_of_integral_pairs (IdealOrbit.integral_pairs (KField m n)) F

theorem E09_family : E09_Family :=
  fun _ _ _ _ _ _ _ F => E09_unconditional F

theorem FRONTIER_PRIME_FINAL :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E09 E09_family

end FrontierPrime.Expanded
