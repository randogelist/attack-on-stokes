import FRONTIER_HULL_NSE_B_L3_LIMIT_REALIZATION

/-!
# Periodic L²-energy decay plus a cubic majorant → adjusted NSE-B

This module reduces the previously audited unit-cell L³-limit premise to:

* one concrete periodic unforced global solution;
* integrability of its unit-cell cubic density;
* vanishing of its unit-cell quadratic mass at positive infinity; and
* one uniform majorant comparing cubic mass with quadratic mass.

The majorant is the exact place where a uniform spatial bound or a suitable
interpolation theorem may later be inserted. No axiom declaration and no
`sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Unit-cell quadratic velocity mass of a concrete Methlib solution. -/
def cubeL2Mass (s : Solution realAnalysis) (t : ℝ) : ℝ :=
  ∫ x in periodCell,
    (euclideanNorm3 ((shiftInitial s t) x)) ^ (2 : ℕ)

/-- Reduced energy-decay certificate. The direct cubic majorant is designed
for later discharge from a uniform pointwise bound or an interpolation bound. -/
structure FrontierL2MajorantCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  integrableCube :
    ∀ t : ℝ,
      IntegrableOn
        (fun x =>
          (euclideanNorm3 ((shiftInitial solution t) x)) ^ (3 : ℕ))
        periodCell
  cubeL2MassVanishes : VanishesAtInfinity (cubeL2Mass solution)
  majorantConstant : ℝ
  majorantPositive : 0 < majorantConstant
  cubeL3_le :
    ∀ t : ℝ,
      cubeL3Mass solution t ≤ majorantConstant * cubeL2Mass solution t

/-- A positive constant multiple of a function vanishing at infinity also
vanishes at infinity. This is the scalar order engine of the realization. -/
theorem vanishesAtInfinity_const_mul
    {f : ℝ → ℝ} (hf : VanishesAtInfinity f)
    {C : ℝ} (hC : 0 < C) :
    VanishesAtInfinity (fun t => C * f t) := by
  intro δ hδ
  have hδC : 0 < δ / C := div_pos hδ hC
  rcases hf (δ / C) hδC with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  intro t ht
  have hsmall : f t < δ / C := hT t ht
  calc
    C * f t < C * (δ / C) := mul_lt_mul_of_pos_left hsmall hC
    _ = δ := by field_simp [ne_of_gt hC]

/-- Domination by a function vanishing at infinity transfers the limit. -/
theorem vanishesAtInfinity_of_le
    {f g : ℝ → ℝ}
    (hg : VanishesAtInfinity g)
    (hfg : ∀ t : ℝ, f t ≤ g t) :
    VanishesAtInfinity f := by
  intro δ hδ
  rcases hg δ hδ with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  intro t ht
  exact lt_of_le_of_lt (hfg t) (hT t ht)

/-- The L² decay and uniform majorant imply the exact L³ limit required by
`FrontierL3LimitCertificate`. -/
theorem FrontierL2MajorantCertificate.cubeL3MassVanishes
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierL2MajorantCertificate ν u₀) :
    VanishesAtInfinity (cubeL3Mass cert.solution) := by
  apply vanishesAtInfinity_of_le
    (vanishesAtInfinity_const_mul cert.cubeL2MassVanishes cert.majorantPositive)
  intro t
  exact cert.cubeL3_le t

/-- An L²-majorant certificate generates the already audited L³-limit
certificate. -/
def FrontierL2MajorantCertificate.toL3LimitCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierL2MajorantCertificate ν u₀) :
    FrontierL3LimitCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    integrableCube := cert.integrableCube
    cubeMassVanishes := cert.cubeL3MassVanishes }

/-- Proposition-valued endpoint for the generated L³ certificate. -/
theorem FrontierL2MajorantCertificate.certifiedL3
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierL2MajorantCertificate ν u₀) :
    CertifiedFrontierL3LimitHull ν u₀ := by
  exact ⟨cert.toL3LimitCertificate⟩

/-- Exact class of data carrying the L²-decay/majorant certificate. -/
def CertifiedFrontierL2MajorantHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (FrontierL2MajorantCertificate ν u₀)

/-- The L²-majorant class realizes the audited L³-limit hull. -/
theorem certified_frontier_l2_majorant_hull_l3_realization :
    FrontierL3LimitRealization CertifiedFrontierL2MajorantHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toL3LimitCertificate⟩

/-- Formal closure for the exact L²-majorant certificate class. -/
theorem CERTIFIED_FRONTIER_L2_MAJORANT_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedFrontierL2MajorantHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_OF_L3_LIMIT_REALIZATION
    CertifiedFrontierL2MajorantHull
    certified_frontier_l2_majorant_hull_l3_realization ν u₀ hcert

/-- External analytic realization reduced to the L²-decay/majorant
certificate. -/
def FrontierL2MajorantRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedFrontierL2MajorantHull ν u₀

/-- An L²-majorant realization supplies the audited L³-limit interface. -/
theorem realization_of_l2_majorant_realization
    (Hull : FrontierPredicate)
    (realize : FrontierL2MajorantRealization Hull) :
    FrontierL3LimitRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toL3LimitCertificate⟩

/-- Frozen analytic endpoint. The sole remaining premise is construction of a
concrete global solution with L²-cell decay and a uniform cubic majorant. -/
theorem FRONTIER_HULL_NSE_B_OF_L2_MAJORANT_REALIZATION
    (Hull : FrontierPredicate)
    (realize : FrontierL2MajorantRealization Hull)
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
  exact FRONTIER_HULL_NSE_B_OF_L3_LIMIT_REALIZATION Hull
    (realization_of_l2_majorant_realization Hull realize) ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
