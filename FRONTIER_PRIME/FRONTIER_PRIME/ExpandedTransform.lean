import FRONTIER_PRIME.Euler.FieldDensity
import FRONTIER_PRIME.Euler.KernelContinuity
import FRONTIER_PRIME.ExpandedTheta

/-! The remaining field identity uses a continuous, nonnegative function
on the real line. All complex analysis follows from this transformation. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem fieldTheta_continuous (m n : ℕ) : Continuous (fieldTheta m n) :=
  thetaKernel_continuous _ _ _ _

theorem E09_of_transform {m n : ℕ} (h : ThetaTransform m n)
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F :=
  E09_of_theta (reflection_of_transform h) F

def TransformFamily : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ThetaTransform m n

theorem E09_family_of_transform (h : TransformFamily) : E09_Family :=
  fun m n hm he hn hs hc F => E09_of_transform (h m n hm he hn hs hc) F

theorem FRONTIER_PRIME_FINAL_OF_TRANSFORM (h : TransformFamily) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E09 (E09_family_of_transform h)

end FrontierPrime.Expanded
