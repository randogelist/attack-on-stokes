import FRONTIER_HULL_NSE_B_CERTIFICATE

/-!
# Frontier global-flow decay realization → certified Methlib adjusted NSE-B

This module reduces the witness fields required by `FrontierHullCertificate`.
Starting from:

* one concrete periodic unforced global solution from the datum; and
* eventual strict smallness of its unit-cell `L³` integral,

it derives automatically:

* admissibility of every positive-time trace;
* `GlobalPositiveFlow` for every positive shift;
* exact `SmallPeriodicSeed` witnesses; and
* the complete certified frontier-hull NSE-B endpoint.

The remaining analytic theorem for the literal project hull is therefore the
construction of a global solution with the stated eventual unit-cell decay.
No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Restrict closed-half-space analytic/smooth data to the spatial slice at `t = 0`. -/
theorem smoothSpatial_zero_slice
    (f : RSpace → ℝ → ℝ)
    (hf : smoothClosedHalfSpaceReal f) :
    smoothSpatialReal (fun x => f x 0) := by
  let embed : RSpace → RSpace × ℝ := fun x => (x, 0)
  have hembed : ContDiff ℝ ⊤ embed :=
    contDiff_id.prodMk contDiff_const
  have hmaps : Set.MapsTo embed Set.univ
      {z : RSpace × ℝ | 0 ≤ z.2} := by
    intro x hx
    change 0 ≤ (0 : ℝ)
    exact le_rfl
  unfold smoothClosedHalfSpaceReal at hf
  have hcomp : ContDiffOn ℝ ⊤
      ((fun z : RSpace × ℝ => f z.1 z.2) ∘ embed) Set.univ :=
    hf.comp hembed.contDiffOn hmaps
  have hcomp' : ContDiff ℝ ⊤
      ((fun z : RSpace × ℝ => f z.1 z.2) ∘ embed) :=
    contDiffOn_univ.mp hcomp
  unfold smoothSpatialReal
  simpa [embed, Function.comp_def] using hcomp'

/-- Every concrete periodic global solution already contains the stronger
positive-flow data used by the adjusted-B restart theorem. -/
theorem globalPositiveFlow_of_globalSolution
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s) :
    GlobalPositiveFlow ν u₀ s := by
  rcases hs with ⟨hmomentum, hsolenoidal, hinitial,
    hvelocityPeriodic, hsmooth, hpressurePeriodic⟩
  rcases hsmooth with ⟨hsmoothVelocity, hsmoothPressure⟩
  have hsvω : ∀ i : Fin 3,
      ContDiffOn ℝ ⊤ (fun z : RSpace × ℝ => s.velocity z.1 z.2 i)
        {z : RSpace × ℝ | 0 ≤ z.2} := by
    simpa only [vectorSmooth, realAnalysis, smoothClosedHalfSpaceReal] using
      hsmoothVelocity
  have hspω :
      ContDiffOn ℝ ⊤ (fun z : RSpace × ℝ => s.pressure z.1 z.2)
        {z : RSpace × ℝ | 0 ≤ z.2} := by
    simpa only [realAnalysis, smoothClosedHalfSpaceReal] using hsmoothPressure
  refine {
    momentum := hmomentum
    solenoidal := hsolenoidal
    initial := hinitial
    smoothVelocity := ?_
    analyticVelocity := ?_
    analyticPressure := ?_
    velocityPeriodic := hvelocityPeriodic
    pressurePeriodic := hpressurePeriodic }
  · intro i
    exact (hsvω i).of_le (by simp)
  · intro i
    exact (hsvω i).mono (by
      intro z hz
      change 0 < z.2 at hz
      change 0 ≤ z.2
      exact le_of_lt hz)
  · exact hspω.mono (by
      intro z hz
      change 0 < z.2 at hz
      change 0 ≤ z.2
      exact le_of_lt hz)

/-- The initial trace of a concrete periodic global solution is admissible. -/
theorem admissibleInitial_of_globalSolution
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s) :
    admissibleInitial realAnalysis .periodic u₀ := by
  rcases hs with ⟨_hmomentum, hsolenoidal, hinitial,
    hvelocityPeriodic, hsmooth, _hpressurePeriodic⟩
  rcases hsmooth with ⟨hsmoothVelocity, _hsmoothPressure⟩
  have hsvω : ∀ i : Fin 3,
      ContDiffOn ℝ ⊤ (fun z : RSpace × ℝ => s.velocity z.1 z.2 i)
        {z : RSpace × ℝ | 0 ≤ z.2} := by
    simpa only [vectorSmooth, realAnalysis, smoothClosedHalfSpaceReal] using
      hsmoothVelocity
  have htrace : u₀ = fun x => s.velocity x 0 := by
    funext x
    exact (hinitial x).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [htrace]
    intro i
    exact smoothSpatial_zero_slice (fun x t => s.velocity x t i)
      (by simpa only [smoothClosedHalfSpaceReal] using hsvω i)
  · rw [htrace]
    intro x
    exact hsolenoidal x 0 le_rfl
  · rw [htrace]
    intro x j
    exact hvelocityPeriodic x 0 le_rfl j

/-- A positive restart of a concrete periodic global solution is again a
concrete periodic global solution. -/
theorem shifted_globalSolution_of_globalSolution
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t : ℝ) (ht : 0 < t) :
    globalSolution realAnalysis .periodic ν (shiftInitial s t)
      (zeroForce realAnalysis) (shiftSolution s t) := by
  exact shifted_global_solution ν u₀ s t ht
    (globalPositiveFlow_of_globalSolution ν u₀ s hs)

/-- Every positive restart of a concrete periodic global solution has the
`GlobalPositiveFlow` structure required by `PositiveTimeState`. -/
theorem positiveShift_of_globalSolution
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t : ℝ) (ht : 0 < t) :
    GlobalPositiveFlow ν (shiftInitial s t) (shiftSolution s t) := by
  exact globalPositiveFlow_of_globalSolution ν
    (shiftInitial s t) (shiftSolution s t)
    (shifted_globalSolution_of_globalSolution ν u₀ s hs t ht)

/-- Every state reached after two positive shifts is an admissible periodic
initial datum. -/
theorem laterAdmissible_of_globalSolution
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (t τ : ℝ) (ht : 0 < t) (hτ : 0 < τ) :
    admissibleInitial realAnalysis .periodic
      (shiftInitial (shiftSolution s t) τ) := by
  have hshift :
      globalSolution realAnalysis .periodic ν (shiftInitial s t)
        (zeroForce realAnalysis) (shiftSolution s t) :=
    shifted_globalSolution_of_globalSolution ν u₀ s hs t ht
  have hlater :
      globalSolution realAnalysis .periodic ν
        (shiftInitial (shiftSolution s t) τ)
        (zeroForce realAnalysis)
        (shiftSolution (shiftSolution s t) τ) :=
    shifted_globalSolution_of_globalSolution ν
      (shiftInitial s t) (shiftSolution s t) hshift τ hτ
  exact admissibleInitial_of_globalSolution ν
    (shiftInitial (shiftSolution s t) τ)
    (shiftSolution (shiftSolution s t) τ) hlater

/-- The scalar unit-cell smallness data needed to construct an exact Methlib
`SmallPeriodicSeed` at a positive time. -/
def SmallCubeAt
    (ε : ℝ) (ν : PositiveViscosity realAnalysis)
    (s : Solution realAnalysis) (t : ℝ) : Prop :=
  IntegrableOn
      (fun x => (euclideanNorm3 ((shiftInitial s t) x)) ^ (3 : ℕ))
      periodCell ∧
    (∫ x in periodCell,
      (euclideanNorm3 ((shiftInitial s t) x)) ^ (3 : ℕ)) <
      (ε * ν.val) ^ (3 : ℕ)

/-- Reduced analytic certificate.  Compared with `FrontierHullCertificate`,
only the original global solution and eventual unit-cell `L³` decay are
stored; positive shifts, admissibility, and exact small seeds are derived. -/
structure FrontierDecayCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  eventuallySmallCube :
    ∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧ SmallCubeAt ε ν solution t

/-- Eventual unit-cell smallness plus global regularity constructs the exact
`SmallPeriodicSeed` required by Methlib. -/
theorem FrontierDecayCertificate.eventuallySmallSeed
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierDecayCertificate ν u₀) :
    ∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧
        SmallPeriodicSeed ε ν (shiftInitial cert.solution t) := by
  intro ε hε
  rcases cert.eventuallySmallCube ε hε with ⟨t, ht, hcube⟩
  have hglobal :
      globalSolution realAnalysis .periodic ν
        (shiftInitial cert.solution t)
        (zeroForce realAnalysis)
        (shiftSolution cert.solution t) :=
    shifted_globalSolution_of_globalSolution ν u₀ cert.solution
      cert.globalSolutionWitness t ht
  have hadmissible :
      admissibleInitial realAnalysis .periodic
        (shiftInitial cert.solution t) :=
    admissibleInitial_of_globalSolution ν
      (shiftInitial cert.solution t)
      (shiftSolution cert.solution t) hglobal
  rcases hadmissible with ⟨hsmooth, hsolenoidal, hperiodic⟩
  have hsmoothω : ∀ i : Fin 3,
      ContDiff ℝ ⊤ (fun x : RSpace =>
        shiftInitial cert.solution t x i) := by
    simpa only [initialSmooth, realAnalysis, smoothSpatialReal] using hsmooth
  have hsmooth' : ∀ i : Fin 3,
      ContDiff ℝ ∞ (fun x : RSpace =>
        shiftInitial cert.solution t x i) := by
    intro i
    exact (hsmoothω i).of_le (by simp)
  exact ⟨t, ht, {
    smooth := hsmooth'
    solenoidal := hsolenoidal
    periodic := hperiodic
    integrableCube := hcube.1
    smallCube := hcube.2 }⟩

/-- A reduced decay certificate generates the previously audited full
frontier certificate. -/
def FrontierDecayCertificate.toCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierDecayCertificate ν u₀) :
    FrontierHullCertificate ν u₀ := by
  refine {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    eventuallySmall := cert.eventuallySmallSeed
    positiveShift := ?_
    laterAdmissible := ?_ }
  · intro t ht
    exact positiveShift_of_globalSolution ν u₀ cert.solution
      cert.globalSolutionWitness t ht
  · intro t τ ht hτ
    exact laterAdmissible_of_globalSolution ν u₀ cert.solution
      cert.globalSolutionWitness t τ ht hτ


/-- Proposition-valued audit endpoint for the full certificate constructed from
an eventual-decay certificate. -/
theorem FrontierDecayCertificate.certified
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : FrontierDecayCertificate ν u₀) :
    CertifiedFrontierHull ν u₀ := by
  exact ⟨cert.toCertificate⟩

/-- Exact class generated by reduced global-flow/decay certificates. -/
def CertifiedFrontierDecayHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (FrontierDecayCertificate ν u₀)

/-- The reduced certificate class realizes the existing certified hull. -/
theorem certified_frontier_decay_hull_realization :
    FrontierHullRealization CertifiedFrontierDecayHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toCertificate⟩

/-- Formal closure for the reduced global-flow/decay class. -/
theorem CERTIFIED_FRONTIER_DECAY_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedFrontierDecayHull ν u₀) :
    hasGlobalSolution realAnalysis .periodic ν u₀
        (zeroForce realAnalysis) ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (τ : ℝ), 0 < τ →
      ∃ (t : ℝ) (uLate : RInitial),
        0 < t ∧
        admissibleInitial realAnalysis .periodic uLate ∧
        PositiveTimeState ε ν uLate ∧
        hasGlobalSolution realAnalysis .periodic ν uLate
          (zeroForce realAnalysis) := by
  exact FRONTIER_HULL_NSE_B_OF_REALIZATION
    CertifiedFrontierDecayHull
    certified_frontier_decay_hull_realization ν u₀ hcert

/-- External analytic hull realization reduced to two concrete properties:
a global periodic solution and eventual strict unit-cell `L³` decay. -/
def FrontierDecayRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedFrontierDecayHull ν u₀

/-- A reduced decay realization supplies the full realization interface. -/
theorem realization_of_decay_realization
    (Hull : FrontierPredicate)
    (realize : FrontierDecayRealization Hull) :
    FrontierHullRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toCertificate⟩

/-- Frozen analytic endpoint.  The only remaining named premise is the
construction, for each literal frontier-hull datum, of one global solution
with eventual strict unit-cell `L³` decay. -/
theorem FRONTIER_HULL_NSE_B_OF_DECAY_REALIZATION
    (Hull : FrontierPredicate)
    (realize : FrontierDecayRealization Hull)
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
  exact FRONTIER_HULL_NSE_B_OF_REALIZATION Hull
    (realization_of_decay_realization Hull realize) ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
