import Spine.PCDPhysical.InfiniteEvent
import Spine.NSET3PrefixCore

/-! Specialize the independently checked constructive T3 prefix core to
the actual centered cubic-lattice one-arm events. -/
namespace IsingMatching.PC31Physical
open Set Filter MeasureTheory
open scoped ENNReal Topology

def pc31OneArmWindows (n : ℕ) : Set Configuration := oneArm (n+1)

theorem PC31_ONE_ARM_WINDOWS_ANTITONE : Antitone pc31OneArmWindows := by
  intro a b hab
  exact PCD_BOUNDARY_EVENTS_ANTITONE (Nat.succ_le_succ hab)

noncomputable def pc31PrefixCount (n : ℕ) (ω : Configuration) : ℕ :=
  NSET3Prefix.prefixCount pc31OneArmWindows n ω

noncomputable def pc31PrefixBudget (n : ℕ) (ω : Configuration) : ℝ≥0∞ :=
  NSET3Prefix.prefixBudget pc31OneArmWindows n ω

noncomputable def pc31RadiusBudget (ω : Configuration) : ℝ≥0∞ :=
  NSET3Prefix.radiusBudget pc31OneArmWindows ω

theorem PC31_PREFIX_COUNT_LE (n : ℕ) (ω : Configuration) :
    pc31PrefixCount n ω ≤ n :=
  NSET3Prefix.prefixCount_le pc31OneArmWindows n ω

theorem PC31_PREFIX_COUNT_GT (n M : ℕ) (ω : Configuration) :
    M < pc31PrefixCount n ω ↔ M < n ∧ ω ∈ oneArm (M+1) :=
  NSET3Prefix.prefixCount_gt pc31OneArmWindows PC31_ONE_ARM_WINDOWS_ANTITONE n M ω

theorem PC31_PREFIX_BUDGET_GT (n M : ℕ) (ω : Configuration) :
    (M : ℝ≥0∞) < pc31PrefixBudget n ω ↔ M < n ∧ ω ∈ oneArm (M+1) :=
  NSET3Prefix.prefixBudget_gt pc31OneArmWindows PC31_ONE_ARM_WINDOWS_ANTITONE n M ω

theorem PC31_PREFIX_TAIL_EVENT (n M : ℕ) (hn : M < n) :
    {ω | (M : ℝ≥0∞) < pc31PrefixBudget n ω} = oneArm (M+1) :=
  NSET3Prefix.prefixTailEvent pc31OneArmWindows PC31_ONE_ARM_WINDOWS_ANTITONE n M hn

theorem PC31_PREFIX_COUNT_ALL (ω : Configuration)
    (h : ∀ j, ω ∈ oneArm (j+1)) (n : ℕ) :
    pc31PrefixCount n ω = n :=
  NSET3Prefix.prefixCount_all pc31OneArmWindows ω h n

theorem PC31_RADIUS_BUDGET_TOP :
    {ω | pc31RadiusBudget ω = ∞} = infiniteOrigin :=
  (NSET3Prefix.budgetTop_eq_iInter pc31OneArmWindows PC31_ONE_ARM_WINDOWS_ANTITONE).trans
    PCD_ORIGIN_INFINITE_EQ_IINTER.symm

theorem PC31_RADIUS_ESCAPE (ω : Configuration)
    (h : pc31RadiusBudget ω = ∞) :
    Tendsto (fun n => pc31PrefixBudget n ω) atTop (𝓝 ∞) :=
  NSET3Prefix.radiusEscape pc31OneArmWindows PC31_ONE_ARM_WINDOWS_ANTITONE ω h

end IsingMatching.PC31Physical
