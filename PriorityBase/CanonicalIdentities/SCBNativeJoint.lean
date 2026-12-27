import PNorm.Spine.Classes
import MethbokeAddon.EhrenfestObstruction.Root

set_option autoImplicit false

namespace PNorm.SCBNativeJoint
open MethbokeAddon.EhrenfestObstruction

def SCB : Prop :=
  ∃ ν : ℝ, StoppedCommutatorBound ν

def NSE_global : Prop :=
  ∀ ν : ℝ, 0 < ν → NSE_B ν

def Physical : Prop :=
  SCB → ¬ NSE_global

def Complexity : Prop :=
  SCB → PNorm.P ≠ PNorm.NP

def Statement : Prop :=
  SCB → (¬ NSE_global ∧ PNorm.P ≠ PNorm.NP)

theorem physical : Physical := by
  intro hSCB hglobal
  obtain ⟨ν, hs⟩ := hSCB
  have hν : 0 < ν := by
    obtain ⟨hν, _⟩ := hs
    exact hν
  exact EHRENFEST_OBSTRUCTION ν hν hs (hglobal ν hν)

theorem assemble (hc : Complexity) : Statement :=
  fun h => ⟨physical h, hc h⟩

theorem statement_iff_complexity :
    Statement ↔ Complexity :=
  ⟨fun hj h => (hj h).2, assemble⟩

end PNorm.SCBNativeJoint
