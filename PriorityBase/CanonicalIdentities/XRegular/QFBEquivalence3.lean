import QuasiFeffermanB.Endpoints.Root
import NSEABReduction
import XRegular.StrongMeasuremanBudget

/-! The fixed-viscosity H0108 reduction with its periodic side expressed
through the spherical Galerkin actions at each datum's own QFB time. -/

namespace AttackOnStokes.XRegular

open MethbokeAddon MethbokeAddon.EhrenfestObstruction MethbokeAddon.NSEABReduction
open scoped ENNReal

/-- Supremum over all native cutoff actions on the three-torus. -/
noncomputable def qfbBudget3 (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) : ℝ≥0∞ :=
  ⨆ n, action (torusDensity ν hν a) (torusQFBWindow ν a) n

theorem nseB_iff_all_qfb_budgets_finite (ν : ℝ) (hν : 0 < ν) :
    NSE_B ν ↔ ∀ a : SmoothDatum, qfbBudget3 ν hν a < ⊤ := by
  constructor
  · intro h a
    exact (T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν a).mp (h a.val a.property)
  · intro h a ha
    exact (T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν ⟨a, ha⟩).mpr (h ⟨a, ha⟩)

theorem periodic_obstruction_iff_qfb_budget_top (ν : ℝ) (hν : 0 < ν) :
    PeriodicObstruction ν ↔ ∃ a : SmoothDatum, qfbBudget3 ν hν a = ⊤ := by
  rw [← not_NSE_B_iff_obstruction ν hν, nseB_iff_all_qfb_budgets_finite ν hν]
  simp [not_forall]

/-- At fixed positive viscosity, the literal three-dimensional domain equivalence
holds exactly when whole-space obstruction and periodic QFB budget divergence transfer
in both directions. -/
theorem nseAB_iff_qfb_obstruction_transfer (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ NSE_B ν) ↔
      (WholeSpaceObstruction ν ↔ ∃ a : SmoothDatum, qfbBudget3 ν hν a = ⊤) :=
  (equivalence_iff_obstruction_transfer ν hν).trans
    (iff_congr Iff.rfl (periodic_obstruction_iff_qfb_budget_top ν hν))

/-- The same transfers characterize when the whole-space solvability assertion
can be tested by finiteness of every three-torus QFB budget. -/
theorem nseA_qfb_criterion_iff_obstruction_transfer (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ ∀ a : SmoothDatum, qfbBudget3 ν hν a < ⊤) ↔
      (WholeSpaceObstruction ν ↔ PeriodicObstruction ν) :=
  (iff_congr Iff.rfl (nseB_iff_all_qfb_budgets_finite ν hν).symm).trans
    (equivalence_iff_obstruction_transfer ν hν)

open SingularClosure QuasiFeffermanB

/-- PO07 for the energy representative of this very same smooth torus datum. -/
def qfbTails3 (ν : ℝ) (a : SmoothDatum) : Prop :=
  let b := criticalL2Representative a.val
  (∃ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν b u G) ∧
  ∀ (u : Velocity) (G : WeakGradientTrajectory), CriticalLerayHopf ν b u G →
    HasSmoothTail ν u (safeCutoff b ν) ∧ ∀ δ : ℝ, torusQFBWindow ν a < δ →
      HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ

theorem qfbTails3_of_smooth (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) : qfbTails3 ν a :=
  QUASI_FEFFERMAN_B_COMPOSED ν hν (criticalL2Representative a.val)
    (WeakFouriermanB.smooth_datum_energySigmaZero a.property)

/-- A periodic witness on the obstruction side has both an infinite cutoff
budget at its own QFB time and the full PO07 conclusion for its weak paths.
The cross-domain transfer of such witnesses is the remaining equivalence. -/
theorem nseAB_iff_transfer_with_qfb_tails (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ NSE_B ν) ↔
      (WholeSpaceObstruction ν ↔ ∃ a : SmoothDatum, qfbBudget3 ν hν a = ⊤ ∧ qfbTails3 ν a) := by
  apply (nseAB_iff_qfb_obstruction_transfer ν hν).trans
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨a, h⟩
    exact ⟨a, h, qfbTails3_of_smooth ν hν a⟩
  · rintro ⟨a, h, _⟩
    exact ⟨a, h⟩

/-- The periodic obstruction is confined to the interval up to and including
the original cutoff. Every Leray–Hopf path from the same datum still satisfies PO07. -/
theorem nseAB_iff_transfer_before_qfb_cutoff (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ NSE_B ν) ↔
      (WholeSpaceObstruction ν ↔ ∃ (a : SmoothDatum) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞),
        WeakFouriermanB.MaximalClassicalFront ν a.val u p τ ∧
        τ ≤ ENNReal.ofReal (torusQFBWindow ν a) ∧ qfbTails3 ν a) := by
  apply (nseAB_iff_transfer_with_qfb_tails ν hν).trans
  apply iff_congr Iff.rfl
  have before (a : SmoothDatum) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
      (F : WeakFouriermanB.MaximalClassicalFront ν a.val u p τ) :
      qfbBudget3 ν hν a = ⊤ ↔ τ ≤ ENNReal.ofReal (torusQFBWindow ν a) := by
    simpa only [qfbBudget3, not_lt, top_le_iff] using
      (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F (torusQFBWindow ν a)
        (CUTOFF_NONNEG (criticalL2Representative a.val) hν)).not
  constructor
  · rintro ⟨a, h, tails⟩
    obtain ⟨τ, u, p, F⟩ := WeakFouriermanB.smooth_datum_maximal_classical_front_exists ν hν a.val a.property
    exact ⟨a, u, p, τ, F, (before a u p τ F).mp h, tails⟩
  · rintro ⟨a, u, p, τ, F, h, tails⟩
    exact ⟨a, (before a u p τ F).mpr h, tails⟩

end AttackOnStokes.XRegular
