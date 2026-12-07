import AttackOnCollatz.Definitions
import FrontierSuper.Constructive27

/-!
# Constructive first-return front door inside `AttackOnCollatz`

This module integrates the separately checked `FrontierSuper` first-return
spine with the root `AttackOnCollatz.step` and `AttackOnCollatz.iterate`
definitions. The primary total-variation target remains unchanged.

The stable endpoint accepts abstract well-foundedness of the first-return
relation. Generic well-founded measures, lexicographic phase/depth measures,
finite lexicographic certificates, residue-only certificates, and affine
certificates remain explicit sufficient providers.

All theorem families remain conditional on the explicit `20 mod 27` capture
inputs and on their stated termination input.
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

abbrev FirstReturnWellFounded27 : Prop :=
  FrontierSuper.FirstReturnWellFounded27

abbrev ReturnMeasure27 {α : Type*} (r : α → α → Prop)
    (measure : ℕ → α) : Prop :=
  FrontierSuper.ReturnMeasure27 r measure

abbrev NatLexReturnMeasure27 (phase depth : ℕ → ℕ) : Prop :=
  FrontierSuper.NatLexReturnMeasure27 phase depth

abbrev FiniteLexReturnCertificate27 :=
  FrontierSuper.FiniteLexReturnCertificate27

abbrev FiniteReturnCertificate27 :=
  FrontierSuper.FiniteReturnCertificate27

abbrev AffineReturnCertificate27 :=
  FrontierSuper.AffineReturnCertificate27

/-- Direct root-package endpoint from bad-orbit capture and abstract
well-foundedness of the first-return relation. -/
theorem WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded FrontierSuper.FirstReturn27) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.BAD_CAPTURE_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture hWF)

/-- Stable integrated front door: the two Monks-style capture clauses plus
abstract first-return well-foundedness imply the root Collatz conjecture. -/
theorem MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded FrontierSuper.FirstReturn27) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle hWF)

/-- Direct root-package endpoint from bad-orbit capture and a measure into an
arbitrary well-founded relation. -/
theorem RETURN_MEASURE_27_IMPLIES_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.BAD_CAPTURE_AND_RETURN_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture hWF measure hMeasure)

/-- Integrated generic-measure front door. -/
theorem MONKS_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ
    {α : Type*} {r : α → α → Prop}
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (hWF : WellFounded r) (measure : ℕ → α)
    (hMeasure : ReturnMeasure27 r measure) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_RETURN_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle hWF measure hMeasure)

/-- Direct root-package endpoint from bad-orbit capture and a lexicographic
phase/depth measure. -/
theorem NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture phase depth hMeasure)

/-- Integrated phase-then-depth lexicographic front door. -/
theorem MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (phase depth : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase depth) : CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle phase depth hMeasure)

/-- Direct root-package endpoint from bad-orbit capture and a finite
phase/depth certificate. -/
theorem FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : FrontierSuper.FiniteLexReturnCertificate27.Valid C depth) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture C depth hvalid)

/-- Integrated finite phase/depth certificate front door. -/
theorem MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : FrontierSuper.FiniteLexReturnCertificate27.Valid C depth) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle C depth hvalid)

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

/-- Integrated residue-only front door. -/
theorem MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27)
    (hvalid : FrontierSuper.FiniteReturnCertificate27.Valid C) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle C hvalid)

/-- Direct root-package endpoint from bad-orbit capture and a finite affine
return certificate. -/
theorem AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27)
    (hvalid : FrontierSuper.AffineReturnCertificate27.Valid C) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.AFFINE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hCapture C hvalid)

/-- Integrated affine first-return certificate front door. -/
theorem MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : AffineReturnCertificate27)
    (hvalid : FrontierSuper.AffineReturnCertificate27.Valid C) :
    CollatzConjecture :=
  collatzConjecture_of_frontierShortcutCollatz
    (FrontierSuper.MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
      hdiv hcycle C hvalid)

end AttackOnCollatz
