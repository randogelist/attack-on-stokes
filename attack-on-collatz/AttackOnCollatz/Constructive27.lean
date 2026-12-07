import AttackOnCollatz.Definitions
import FrontierSuper.Constructive27

/-!
# Constructive first-return front door inside `AttackOnCollatz`

This module integrates the separately checked `FrontierSuper` first-return
spine with the root `AttackOnCollatz.step` and `AttackOnCollatz.iterate`
definitions.  The primary total-variation target remains unchanged.

The theorem remains conditional on the two published `20 mod 27` capture
clauses and on one valid finite first-return residue certificate.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Convergence for the root package's shortcut Collatz iteration. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, iterate k n = 1

/-- Universal Collatz closure for the root package's shortcut map. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ReachesOne n

/-- The two packages use definitionally identical shortcut maps. -/
theorem step_eq_frontier (n : ℕ) :
    step n = FrontierSuper.shortcut n := by
  rfl

/-- The root and first-return packages therefore have identical finite
shortcut trajectories. -/
theorem iterate_eq_frontier (k n : ℕ) :
    iterate k n = FrontierSuper.iter FrontierSuper.shortcut k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change iterate k (step n) =
        FrontierSuper.iter FrontierSuper.shortcut k (FrontierSuper.shortcut n)
      rw [step_eq_frontier]
      exact ih (FrontierSuper.shortcut n)

theorem reachesOne_iff_frontier (n : ℕ) :
    ReachesOne n ↔ FrontierSuper.ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← iterate_eq_frontier]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [iterate_eq_frontier]
    exact hk

/-- Translate the checked first-return package's shortcut closure to the root
`AttackOnCollatz` formulation. -/
theorem collatzConjecture_of_frontierShortcutCollatz
    (h : FrontierSuper.ShortcutCollatz) : CollatzConjecture := by
  intro n hn
  exact (reachesOne_iff_frontier n).2 (h n hn)

abbrev TwentyModTwentySeven (n : ℕ) : Prop :=
  FrontierSuper.TwentyModTwentySeven n

abbrev DivergentOrbitHitsTwentyModTwentySeven : Prop :=
  FrontierSuper.DivergentOrbitHitsTwentyModTwentySeven

abbrev NontrivialCycleHitsTwentyModTwentySeven : Prop :=
  FrontierSuper.NontrivialCycleHitsTwentyModTwentySeven

abbrev BadOrbitHitsTwentyModTwentySeven : Prop :=
  FrontierSuper.BadOrbitHitsTwentyModTwentySeven

abbrev FirstReturn27 (m n : ℕ) : Prop :=
  FrontierSuper.FirstReturn27 m n

abbrev FiniteReturnCertificate27 :=
  FrontierSuper.FiniteReturnCertificate27

/-- Direct root-package endpoint from bad-orbit capture and a finite residue
certificate. -/
theorem FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27)
    (hvalid : FrontierSuper.FiniteReturnCertificate27.Valid C) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture C hvalid)

/-- Integrated constructive front door: the two Monks-style capture clauses
plus one valid finite first-return certificate imply the root Collatz
conjecture. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27)
    (hvalid : FrontierSuper.FiniteReturnCertificate27.Valid C) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle C hvalid)

end AttackOnCollatz
