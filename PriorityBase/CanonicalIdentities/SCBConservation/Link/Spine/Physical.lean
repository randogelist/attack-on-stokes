import SCBConservation.Link.Spine.ProofTransfer
import SCBConservation.Link.Spine.Trials

/-!
The inputs are a proof in the project calculus, a CH eliminator when
needed, and a sound physical interpretation of the selected checker.
-/
set_option autoImplicit false
namespace SCBConservation.Link
open MethbokeAddon.EhrenfestObstruction

theorem from_zfc (P : Presentation) (C : Scheme) (sound : CompactSound P.D C)
    (h : Proves ZFC P.S) : SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global := by
  have hs := scb_of_windows sound (base_standard P h)
  exact ⟨hs, SCBGoal01.main hs⟩

/-- Only the single test needs a proof translation. -/
theorem from_translation (P : Presentation) (C : Scheme)
    (dropCH : Proves ZFC_CH P.D.statement → Proves ZFC P.D.statement)
    (sound : CompactSound P.D C) (h : Proves ZFC_CH P.S) :
    Proves ZFC P.S ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global := by
  have hz := (remove_for P dropCH).mp h
  exact ⟨hz, from_zfc P C sound hz⟩

/-- Specialize to the finite experiment itself. -/
theorem for_test (D : Test) (C : Scheme) (L : Unconditional.ConstructibleCase)
    (sound : CompactSound D C) (h : Proves ZFC_CH D.statement) :
    Proves ZFC D.statement ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global := by
  have hz := (Unconditional.for_test (Unconditional.of_constructible_case L) D).mp h
  have hs := scb_of_windows sound (test_standard (D := D) hz)
  exact ⟨hz, hs, SCBGoal01.main hs⟩

/-- Same viscosity for the stopped law and the failure of NSE_B. -/
theorem witness (P : Presentation) (C : Scheme)
    (L : Unconditional.ConstructibleCase) (sound : CompactSound P.D C)
    (h : Proves ZFC_CH P.S) :
    ∃ ν : ℝ, 0 < ν ∧ StoppedCommutatorBound ν ∧ ¬ NSE_B ν :=
  SCBGoal01.witness (scb_of_windows sound (ch_standard P L h).2)

/-- A sufficient criterion stated with the actual rational trial relation. -/
theorem via_trials (P : Presentation) (C : Scheme)
    (L : Unconditional.ConstructibleCase) (s : TrialSound P.D C)
    (h : Proves ZFC_CH P.S) :
    Proves ZFC P.S ∧ Native.Bounded ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global := by
  obtain ⟨hz, hu⟩ := ch_standard P L h
  have hs := scb_of_windows (compact_of_trials s) hu
  exact ⟨hz, bounded_of_trials s hu, hs, SCBGoal01.main hs⟩

/-- Existing one-experiment-at-a-time route. The separate restart
hypothesis is kept explicit because the individual witnesses can vary. -/
theorem via_restart (P : Presentation) (L : Unconditional.ConstructibleCase)
    (s : CofinalSound P.D) (restart : Native.Bounded → SCBGoal01.SCB)
    (h : Proves ZFC_CH P.S) :
    Proves ZFC P.S ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global := by
  obtain ⟨hz, hu⟩ := ch_standard P L h
  have hs := restart (bounded_of_uniform s hu)
  exact ⟨hz, hs, SCBGoal01.main hs⟩

theorem via_exact (P : Presentation) (L : Unconditional.ConstructibleCase)
    (checker : Native.ExactChecker P.D) (analysis : Native.Analysis)
    (h : Proves ZFC_CH P.S) :
    Proves ZFC P.S ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global :=
  via_restart P L (cofinal_of_exact checker) analysis.compactRestart h

end SCBConservation.Link
