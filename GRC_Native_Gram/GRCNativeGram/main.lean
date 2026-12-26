import GRCNativeGram.Spine.LocalModel
import GRCNativeGram.Spine.Tensor

/-!
# Generalized Ramanujan and the balanced Gram criterion

All equivalences are relative to the same explicit realization of the
automorphic interface. The realization and GRC are not asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace GRCNativeGram

open BKQ.RHRamanujan.Literature
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification
open LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

universe u v w
variable {A : AutomorphicGRCInterface.{u,v,w}}

theorem CX_GRC_IFF_NATIVE_GRAM (R : Realization A) :
    CX_GRC A ↔ NativeGram R := by
  constructor
  · intro h K _ _ n hn π p
    exact (WEIL_BOUNDED_IFF_NATIVE_GRAM (R.model K n hn π p)).mp
      ((R.local_LLC K n hn π p).mp (h K n hn π p))
  · intro h K _ _ n hn π p
    exact (R.local_LLC K n hn π p).mpr
      ((WEIL_BOUNDED_IFF_NATIVE_GRAM (R.model K n hn π p)).mpr
        (h K n hn π p))

theorem CX_GRC_IFF_POWER_ONE (R : Realization A) :
    CX_GRC A ↔
      ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
        (hn : 1 ≤ n) (π : A.unitaryCuspidalRep K n) (p : A.place K),
        satakeBalancedPowerMass (R.model K n hn π p).S 1 = 2 * (n : ℝ) := by
  constructor
  · intro h K _ _ n hn π p
    have hs := (WEIL_BOUNDED_IFF_UNIT_RADII (R.model K n hn π p)).mp
      ((R.local_LLC K n hn π p).mp (h K n hn π p))
    have hm := (SATAKE_BALANCED_POWER_MASS_ONE_EQ_BASELINE_IFF_RAMANUJAN
      (R.model K n hn π p).S).mpr hs
    rw [(R.model K n hn π p).rank_eq] at hm
    exact hm
  · intro h K _ _ n hn π p
    apply (R.local_LLC K n hn π p).mpr
    apply (WEIL_BOUNDED_IFF_UNIT_RADII (R.model K n hn π p)).mpr
    apply (SATAKE_BALANCED_POWER_MASS_ONE_EQ_BASELINE_IFF_RAMANUJAN
      (R.model K n hn π p).S).mp
    rw [(R.model K n hn π p).rank_eq]
    exact h K n hn π p

/-- The tensor norm criterion on exactly the same local packets. -/
theorem CX_GRC_IFF_TENSOR_MASS (R : Realization A) :
    CX_GRC A ↔
      ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
        (hn : 1 ≤ n) (π : A.unitaryCuspidalRep K n) (p : A.place K),
        tensorMass (R.model K n hn π p).S = 2 * (n : ℝ) := by
  simp only [TENSOR_MASS_EQ_POWER_ONE]
  exact CX_GRC_IFF_POWER_ONE R

end GRCNativeGram
