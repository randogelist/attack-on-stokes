import MethbokeAddon.EhrenfestObstruction.Root

/-! Goal 01. The positive viscosity is part of the unweighted stopped bound. -/

set_option autoImplicit false

namespace SCBGoal01
open MethbokeAddon.EhrenfestObstruction

def SCB : Prop :=
  ∃ ν : ℝ, StoppedCommutatorBound ν

def NSE_global : Prop :=
  ∀ ν : ℝ, 0 < ν → NSE_B ν

def Statement : Prop :=
  SCB → ¬ NSE_global

/-- At the very viscosity supplied by the stopped bound. -/
theorem not_NSE_B_at (ν : ℝ) (hs : StoppedCommutatorBound ν) :
    ¬ NSE_B ν := by
  have hν : 0 < ν := by
    obtain ⟨hν, _⟩ := hs
    exact hν
  exact EHRENFEST_OBSTRUCTION ν hν hs

/-- Retain the same positive viscosity and its stopped witness. -/
theorem witness (hSCB : SCB) :
    ∃ ν : ℝ, 0 < ν ∧ StoppedCommutatorBound ν ∧ ¬ NSE_B ν := by
  obtain ⟨ν, hs⟩ := hSCB
  refine ⟨ν, ?_, hs, not_NSE_B_at ν hs⟩
  obtain ⟨hν, _⟩ := hs
  exact hν

theorem not_NSE_B (hSCB : SCB) : ¬ NSE_global := by
  intro hglobal
  obtain ⟨ν, hν, _, hfail⟩ := witness hSCB
  exact hfail (hglobal ν hν)

end SCBGoal01
