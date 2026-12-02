import FRONTIER_HULL_NSE_B_L2_MAJORANT_REALIZATION

/-!
# Uniform pointwise bound plus L² decay → adjusted NSE-B

This module reduces the previously audited unit-cell cubic majorant premise to:

* one concrete periodic unforced global solution;
* integrability of its unit-cell quadratic and cubic densities;
* vanishing of its unit-cell quadratic mass at positive infinity; and
* one uniform pointwise velocity bound.

The elementary inequality `|u|³ ≤ M |u|²` then generates the exact cubic
majorant required by `FrontierL2MajorantCertificate`.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Reduced realization certificate.  The remaining analytic content is one
concrete global solution, L²-cell decay, integrability on the compact period
cell, and a time-uniform pointwise velocity bound. -/
structure FrontierLInfL2Certificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  integrableSquare :
    ∀ t : ℝ,
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (2 : ℕ))
        periodCell
  integrableCube :
    ∀ t : ℝ,
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (3 : ℕ))
        periodCell
  cubeL2MassVanishes : VanishesAtInfinity (cubeL2Mass solution)
  uniformBound : ℝ
  uniformBoundPositive : 0 < uniformBound
  pointwiseBound :
    ∀ (t : ℝ) (x : RSpace),
      euclideanNorm3 ((shiftInitial solution t) x) ≤ uniformBound

/-- A uniform pointwise velocity bound implies the exact unit-cell cubic by
quadratic majorant. -/
theorem FrontierLInfL2Certificate.cubeL3_le
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierLInfL2Certificate ν u₀) (t : ℝ) :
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
              (cert.integrableCube t)
              ((cert.integrableSquare t).const_mul cert.uniformBound)
            exact Filter.Eventually.of_forall (fun x => by
              let r : ℝ :=
                euclideanNorm3 ((shiftInitial cert.solution t) x)
              have hr0 : 0 ≤ r := by
                dsimp [r, euclideanNorm3]
                exact Real.sqrt_nonneg _
              have hrC : r ≤ cert.uniformBound := by
                simpa [r] using cert.pointwiseBound t x
              dsimp [r]
              nlinarith [sq_nonneg r])
    _ = cert.uniformBound *
        (∫ x in periodCell,
          (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ)) := by
            rw [integral_const_mul]

/-- The pointwise-bound certificate generates the already audited
L²-majorant certificate. -/
def FrontierLInfL2Certificate.toL2MajorantCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierLInfL2Certificate ν u₀) :
    FrontierL2MajorantCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    integrableCube := cert.integrableCube
    cubeL2MassVanishes := cert.cubeL2MassVanishes
    majorantConstant := cert.uniformBound
    majorantPositive := cert.uniformBoundPositive
    cubeL3_le := cert.cubeL3_le }

/-- Proposition-valued endpoint for the generated L²-majorant certificate. -/
theorem FrontierLInfL2Certificate.certifiedL2
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierLInfL2Certificate ν u₀) :
    CertifiedFrontierL2MajorantHull ν u₀ := by
  exact ⟨cert.toL2MajorantCertificate⟩

/-- Exact class of data carrying the uniform-bound/L²-decay certificate. -/
def CertifiedFrontierLInfL2Hull : FrontierPredicate :=
  fun ν u₀ => Nonempty (FrontierLInfL2Certificate ν u₀)

/-- The uniform-bound class realizes the audited L²-majorant hull. -/
theorem certified_frontier_linf_l2_hull_l2_realization :
    FrontierL2MajorantRealization CertifiedFrontierLInfL2Hull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toL2MajorantCertificate⟩

/-- Formal closure for the exact uniform-bound/L²-decay certificate class. -/
theorem CERTIFIED_FRONTIER_LINF_L2_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedFrontierLInfL2Hull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_OF_L2_MAJORANT_REALIZATION
    CertifiedFrontierLInfL2Hull
    certified_frontier_linf_l2_hull_l2_realization ν u₀ hcert

/-- External analytic realization reduced to a uniform pointwise bound and
unit-cell L² decay. -/
def FrontierLInfL2Realization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedFrontierLInfL2Hull ν u₀

/-- A uniform-bound realization supplies the audited L²-majorant interface. -/
theorem realization_of_linf_l2_realization
    (Hull : FrontierPredicate)
    (realize : FrontierLInfL2Realization Hull) :
    FrontierL2MajorantRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toL2MajorantCertificate⟩

/-- Frozen analytic endpoint.  The sole remaining premise is construction of a
concrete global solution with unit-cell L² decay, compact-cell integrability,
and a uniform pointwise velocity bound. -/
theorem FRONTIER_HULL_NSE_B_OF_LINF_L2_REALIZATION
    (Hull : FrontierPredicate)
    (realize : FrontierLInfL2Realization Hull)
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
  exact FRONTIER_HULL_NSE_B_OF_L2_MAJORANT_REALIZATION Hull
    (realization_of_linf_l2_realization Hull realize) ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
