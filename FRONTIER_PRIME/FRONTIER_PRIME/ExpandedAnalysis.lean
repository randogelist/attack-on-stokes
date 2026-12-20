import FRONTIER_PRIME.ExpandedEuler
import FRONTIER_PRIME.ExpandedReduction
import FRONTIER_PRIME.AxisUnit

/-! E08 supplies the Euler factors here. The Hadamard statement remains a
proof obligation. Neither product is packaged into the zero-line law. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem E10_of_E09 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∀ F : DedekindContinuation (KField m n), E09_HadamardProduct F → E10_AxisIdentity F := by
  have he := E08_closed m n
  revert he
  delta E08_EulerProduct E09_HadamardProduct E10_AxisIdentity
  delta eulerFactor rCount cCount logDiscK zeroValue eulerTerm
  delta ZeroIndex primesAbove inertiaDegree
  delta kFieldNumberField
  delta KField
  rw [definingPolynomial_eq]
  exact fun hp F h => FrontierPrime.FRONTIER_PRIME_AXIS_IDENTITY (m := m) (n := n)
    (F := F) hm hn hp h

theorem E11_of_E10 {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∀ F : DedekindContinuation (KField m n), E10_AxisIdentity F → E11_UnitIdentity F := by
  delta E10_AxisIdentity E11_UnitIdentity
  delta rCount cCount logDiscK zeroValue eulerTerm psi
  delta localMass
  delta ZeroIndex primesAbove inertiaDegree
  delta kFieldNumberField
  delta KField
  rw [definingPolynomial_eq]
  exact fun F h => FrontierPrime.FRONTIER_PRIME_UNIT_IDENTITY (m := m) (n := n)
    (F := F) hm hn h

def E09_Family : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (KField m n), E09_HadamardProduct F

def E10_Family : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (KField m n), E10_AxisIdentity F

theorem E10_family_of_E09 (h : E09_Family) : E10_Family :=
  fun m n hm he hn hs hc F => E10_of_E09 hm hn F (h m n hm he hn hs hc F)

theorem E12_of_E10 (h : E10_Family) : E12_UniformPsi := by
  apply E12_UniformPsi_eq.mpr
  apply FrontierPrime.FRONTIER_PRIME_UNIFORM_PSI
  apply FrontierPrime.FRONTIER_PRIME_IDENTITIES_IFF_AXIS.mpr
  revert h
  delta E10_Family E10_AxisIdentity
  delta rCount cCount logDiscK zeroValue eulerTerm
  delta ZeroIndex primesAbove inertiaDegree
  delta kFieldNumberField
  delta KField
  rw [definingPolynomial_eq]
  exact fun h => h

theorem FRONTIER_PRIME_FINAL_OF_E09 (h : E09_Family) :
    E02_DepthStatement ∧ E03_HitStatement ∧
      (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E12 (E12_of_E10 (E10_family_of_E09 h))

end FrontierPrime.Expanded
