import FRONTIER_HULL_NSE_B_LINF_L2_REALIZATION

/-!
# Smooth frontier analytic realization → adjusted NSE-B

This module assembles the exact positive-time analytic data isolated by the
B-tier derivation.  It intentionally avoids requiring any estimates for
negative time.  Starting from:

* one concrete periodic unforced global Methlib solution;
* unit-cell quadratic and cubic integrability at nonnegative times;
* unit-cell `L²` mass vanishing at positive infinity; and
* one positive pointwise velocity bound on nonnegative time;

it constructs the already audited `FrontierDecayCertificate`, and hence the
complete adjusted NSE-B endpoint.

The literal PDE construction of this analytic certificate from the project
`FRONTIER_STABILITY_HULL_(1/2)` remains an explicit realization premise.
No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Positive-time analytic certificate matching the exact scope of the smooth
frontier-stability argument.  Unlike `FrontierLInfL2Certificate`, no field is
required at arbitrary negative times. -/
structure SmoothFrontierAnalyticCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  integrableSquare :
    ∀ (t : ℝ), 0 ≤ t →
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (2 : ℕ))
        periodCell
  integrableCube :
    ∀ (t : ℝ), 0 ≤ t →
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (3 : ℕ))
        periodCell
  cubeL2MassVanishes : VanishesAtInfinity (cubeL2Mass solution)
  uniformBound : ℝ
  uniformBoundPositive : 0 < uniformBound
  pointwiseBound :
    ∀ (t : ℝ), 0 ≤ t → ∀ x : RSpace,
      euclideanNorm3 ((shiftInitial solution t) x) ≤ uniformBound

/-- On nonnegative time, the global pointwise bound implies the exact cubic
by quadratic cell-mass majorant. -/
theorem SmoothFrontierAnalyticCertificate.cubeL3_le_nonneg
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierAnalyticCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    cubeL3Mass cert.solution t ≤
      cert.uniformBound * cubeL2Mass cert.solution t := by
  unfold cubeL3Mass cubeL2Mass
  calc
    (∫ x in periodCell,
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (3 : ℕ))
        ≤
      ∫ x in periodCell,
        cert.uniformBound *
          (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ) := by
            apply setIntegral_mono_ae
              (cert.integrableCube t ht)
              ((cert.integrableSquare t ht).const_mul cert.uniformBound)
            exact Filter.Eventually.of_forall (fun x => by
              let r : ℝ :=
                euclideanNorm3 ((shiftInitial cert.solution t) x)
              have hr0 : 0 ≤ r := by
                dsimp [r, euclideanNorm3]
                exact Real.sqrt_nonneg _
              have hrC : r ≤ cert.uniformBound := by
                simpa [r] using cert.pointwiseBound t ht x
              dsimp [r]
              nlinarith [sq_nonneg r])
    _ = cert.uniformBound *
        (∫ x in periodCell,
          (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ)) := by
            rw [integral_const_mul]

/-- Positive-time `L²` decay and a positive uniform bound generate every exact
unit-cell smallness threshold required by `SmallPeriodicSeed`. -/
theorem SmoothFrontierAnalyticCertificate.eventuallySmallCube
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierAnalyticCertificate ν u₀) :
    ∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧ SmallCubeAt ε ν cert.solution t := by
  intro ε hε
  let δ : ℝ := (ε * ν.val) ^ (3 : ℕ)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact pow_pos (mul_pos hε ν.property) 3
  have hδM : 0 < δ / cert.uniformBound :=
    div_pos hδ cert.uniformBoundPositive
  rcases cert.cubeL2MassVanishes
      (δ / cert.uniformBound) hδM with ⟨T, hT⟩
  let t : ℝ := max (max T 0) 1
  have ht : 0 < t := by
    dsimp [t]
    exact lt_of_lt_of_le zero_lt_one (le_max_right (max T 0) 1)
  have ht0 : 0 ≤ t := le_of_lt ht
  have hTt : T ≤ t := by
    exact le_trans (le_max_left T 0) (le_max_left (max T 0) 1)
  have hL2 : cubeL2Mass cert.solution t < δ / cert.uniformBound :=
    hT t hTt
  have hmul :
      cert.uniformBound * cubeL2Mass cert.solution t < δ := by
    calc
      cert.uniformBound * cubeL2Mass cert.solution t
          < cert.uniformBound * (δ / cert.uniformBound) :=
            mul_lt_mul_of_pos_left hL2 cert.uniformBoundPositive
      _ = δ := by
        field_simp [ne_of_gt cert.uniformBoundPositive]
  have hsmall : cubeL3Mass cert.solution t < δ :=
    lt_of_le_of_lt (cert.cubeL3_le_nonneg t ht0) hmul
  refine ⟨t, ht, ?_⟩
  exact ⟨cert.integrableCube t ht0, by
    simpa only [cubeL3Mass, δ] using hsmall⟩

/-- The positive-time analytic certificate generates the already audited
reduced decay certificate. -/
def SmoothFrontierAnalyticCertificate.toDecayCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierAnalyticCertificate ν u₀) :
    FrontierDecayCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    eventuallySmallCube := cert.eventuallySmallCube }

/-- Proposition-valued endpoint for the decay certificate assembled from the
positive-time analytic data. -/
theorem SmoothFrontierAnalyticCertificate.certifiedDecay
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierAnalyticCertificate ν u₀) :
    CertifiedFrontierDecayHull ν u₀ := by
  exact ⟨cert.toDecayCertificate⟩

/-- Exact certificate-defined smooth frontier hull. -/
def CertifiedSmoothFrontierAnalyticHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierAnalyticCertificate ν u₀)

/-- The certificate-defined smooth hull realizes the audited decay interface. -/
theorem certified_smooth_frontier_analytic_hull_decay_realization :
    FrontierDecayRealization CertifiedSmoothFrontierAnalyticHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toDecayCertificate⟩

/-- Formal closure for the exact positive-time analytic certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_ANALYTIC_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierAnalyticHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_OF_DECAY_REALIZATION
    CertifiedSmoothFrontierAnalyticHull
    certified_smooth_frontier_analytic_hull_decay_realization ν u₀ hcert

/-- External realization interface for the literal smooth analytic frontier
hull.  This is the exact remaining PDE formalization boundary. -/
def SmoothFrontierAnalyticRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierAnalyticHull ν u₀

/-- A smooth analytic realization supplies the audited decay interface. -/
theorem realization_of_smooth_frontier_analytic_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierAnalyticRealization Hull) :
    FrontierDecayRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toDecayCertificate⟩

/-- Frozen final implication.  Once the literal project hull is proved to
carry the positive-time analytic certificate, the complete Methlib NSE-B
conclusion follows with no further analytic premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_ANALYTIC_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierAnalyticRealization Hull)
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hHull : Hull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_OF_DECAY_REALIZATION Hull
    (realization_of_smooth_frontier_analytic_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
