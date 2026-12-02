import FRONTIER_HULL_NSE_B_COMPACT_INTEGRABILITY_REALIZATION

/-!
# Eventual cell bound plus exponential energy decay → adjusted NSE-B

This module removes the global-in-space, all-time pointwise bound from the
frontier realization interface.  Smoothness of the concrete Methlib solution
automatically gives a finite pointwise bound on every compact period-cell ×
time slab.  Therefore it is sufficient to supply:

* one concrete periodic unforced global solution;
* one nonnegative transition time;
* one positive pointwise bound on the period cell after that transition time;
* one explicit exponential unit-cell `L²` estimate.

The module combines the compact-slab bound with the eventual bound, derives a
single positive cell bound for all nonnegative times, proves unit-cell `L³`
decay, constructs `FrontierDecayCertificate`, and invokes the complete audited
adjusted NSE-B chain.

No axiom declaration and no `sorry` occur in this module.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Fefferman.ConcreteReal.AdjustedB
namespace FrontierHull

noncomputable section

/-- Euclidean velocity norm is continuous on the complete nonnegative
space-time half-space of a concrete periodic global solution. -/
theorem globalSolution_euclideanNorm3_continuousOn_nonnegative
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s) :
    ContinuousOn
      (fun z : RSpace × ℝ => euclideanNorm3 (s.velocity z.1 z.2))
      {z : RSpace × ℝ | 0 ≤ z.2} := by
  rcases hs with ⟨_hmomentum, _hsolenoidal, _hinitial,
    _hperiodic, hsmooth, _hpressurePeriodic⟩
  rcases hsmooth with ⟨hsmoothVelocity, _hsmoothPressure⟩
  have h0smooth : smoothClosedHalfSpaceReal
      (fun x t => s.velocity x t 0) := hsmoothVelocity 0
  have h1smooth : smoothClosedHalfSpaceReal
      (fun x t => s.velocity x t 1) := hsmoothVelocity 1
  have h2smooth : smoothClosedHalfSpaceReal
      (fun x t => s.velocity x t 2) := hsmoothVelocity 2
  unfold smoothClosedHalfSpaceReal at h0smooth h1smooth h2smooth
  have h0 : ContinuousOn (fun z : RSpace × ℝ => s.velocity z.1 z.2 0)
      {z : RSpace × ℝ | 0 ≤ z.2} := h0smooth.continuousOn
  have h1 : ContinuousOn (fun z : RSpace × ℝ => s.velocity z.1 z.2 1)
      {z : RSpace × ℝ | 0 ≤ z.2} := h1smooth.continuousOn
  have h2 : ContinuousOn (fun z : RSpace × ℝ => s.velocity z.1 z.2 2)
      {z : RSpace × ℝ | 0 ≤ z.2} := h2smooth.continuousOn
  have hsq : ContinuousOn
      (fun z : RSpace × ℝ => normSq3 (s.velocity z.1 z.2))
      {z : RSpace × ℝ | 0 ≤ z.2} := by
    unfold normSq3
    exact ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  unfold euclideanNorm3
  exact hsq.sqrt

/-- Smoothness on the closed half-space supplies a positive uniform velocity
bound on any finite period-cell × time slab. -/
theorem globalSolution_exists_positive_cell_bound_on_slab
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (s : Solution realAnalysis)
    (hs : globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) s)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ T → ∀ x : RSpace, x ∈ periodCell →
        euclideanNorm3 ((shiftInitial s t) x) ≤ M := by
  let slab : Set (RSpace × ℝ) := periodCell ×ˢ Set.Icc (0 : ℝ) T
  have hcell : IsCompact periodCell := by
    unfold periodCell
    exact isCompact_Icc
  have htime : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hcompact : IsCompact slab := by
    dsimp [slab]
    exact hcell.prod htime
  have hcontHalf : ContinuousOn
      (fun z : RSpace × ℝ => euclideanNorm3 (s.velocity z.1 z.2))
      {z : RSpace × ℝ | 0 ≤ z.2} :=
    globalSolution_euclideanNorm3_continuousOn_nonnegative ν u₀ s hs
  have hsubset : slab ⊆ {z : RSpace × ℝ | 0 ≤ z.2} := by
    intro z hz
    change z.1 ∈ periodCell ∧ z.2 ∈ Set.Icc (0 : ℝ) T at hz
    exact hz.2.1
  have hcont : ContinuousOn
      (fun z : RSpace × ℝ => euclideanNorm3 (s.velocity z.1 z.2)) slab :=
    hcontHalf.mono hsubset
  have hbdd : BddAbove
      ((fun z : RSpace × ℝ => euclideanNorm3 (s.velocity z.1 z.2)) '' slab) :=
    hcompact.bddAbove_image hcont
  rcases hbdd with ⟨B, hB⟩
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left 1 B), ?_⟩
  intro t ht htT x hx
  have hz : (x, t) ∈ slab := by
    change x ∈ periodCell ∧ t ∈ Set.Icc (0 : ℝ) T
    exact ⟨hx, ⟨ht, htT⟩⟩
  have himage : euclideanNorm3 (s.velocity x t) ∈
      ((fun z : RSpace × ℝ => euclideanNorm3 (s.velocity z.1 z.2)) '' slab) := by
    exact ⟨(x, t), hz, rfl⟩
  have hleB : euclideanNorm3 (s.velocity x t) ≤ B := hB himage
  change euclideanNorm3 (s.velocity x t) ≤ max 1 B
  exact hleB.trans (le_max_right 1 B)

/-- Realization certificate requiring only an eventual cellwise pointwise
bound.  The initial finite-time cell bound is generated automatically by
compactness. -/
structure SmoothFrontierEventualCellEnergyCertificate
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial) where
  solution : Solution realAnalysis
  globalSolutionWitness :
    globalSolution realAnalysis .periodic ν u₀
      (zeroForce realAnalysis) solution
  transitionTime : ℝ
  transitionTimeNonnegative : 0 ≤ transitionTime
  lateBound : ℝ
  lateBoundPositive : 0 < lateBound
  lateCellBound :
    ∀ (t : ℝ), transitionTime ≤ t → ∀ x : RSpace, x ∈ periodCell →
      euclideanNorm3 ((shiftInitial solution t) x) ≤ lateBound
  initialEnergy : ℝ
  initialEnergyNonnegative : 0 ≤ initialEnergy
  decayRate : ℝ
  decayRatePositive : 0 < decayRate
  cubeL2Mass_le_exp :
    ∀ (t : ℝ), 0 ≤ t →
      cubeL2Mass solution t ≤
        initialEnergy * Real.exp (-(decayRate * t))

/-- Combine the compact initial slab with the supplied eventual cell bound. -/
theorem SmoothFrontierEventualCellEnergyCertificate.exists_global_cell_bound
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ x : RSpace, x ∈ periodCell →
        euclideanNorm3 ((shiftInitial cert.solution t) x) ≤ M := by
  rcases globalSolution_exists_positive_cell_bound_on_slab
      ν u₀ cert.solution cert.globalSolutionWitness
      cert.transitionTime cert.transitionTimeNonnegative with
    ⟨M₀, hM₀, hEarly⟩
  refine ⟨M₀ + cert.lateBound, add_pos hM₀ cert.lateBoundPositive, ?_⟩
  intro t ht x hx
  by_cases htime : t ≤ cert.transitionTime
  · have hle : euclideanNorm3 ((shiftInitial cert.solution t) x) ≤ M₀ :=
      hEarly t ht htime x hx
    nlinarith [cert.lateBoundPositive]
  · have hlate : cert.transitionTime ≤ t := le_of_not_ge htime
    have hle : euclideanNorm3 ((shiftInitial cert.solution t) x) ≤
        cert.lateBound := cert.lateCellBound t hlate x hx
    nlinarith [hM₀]

/-- Compact-cell smoothness supplies the quadratic integrability used in the
majorant estimate. -/
theorem SmoothFrontierEventualCellEnergyCertificate.integrableSquare
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn
      (fun x =>
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ))
      periodCell := by
  exact globalSolution_integrable_norm_pow_periodCell ν u₀ cert.solution
    cert.globalSolutionWitness t ht 2

/-- Compact-cell smoothness supplies the cubic integrability required by the
small-seed predicate. -/
theorem SmoothFrontierEventualCellEnergyCertificate.integrableCube
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn
      (fun x =>
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (3 : ℕ))
      periodCell := by
  exact globalSolution_integrable_norm_pow_periodCell ν u₀ cert.solution
    cert.globalSolutionWitness t ht 3

/-- The exponential energy estimate supplies the order-form `L²` decay. -/
theorem SmoothFrontierEventualCellEnergyCertificate.cubeL2MassVanishes
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀) :
    VanishesAtInfinity (cubeL2Mass cert.solution) := by
  have hmajorant : VanishesAtInfinity
      (fun t : ℝ => cert.initialEnergy * Real.exp (-(cert.decayRate * t))) :=
    vanishesAtInfinity_const_mul_exp_neg cert.initialEnergy cert.decayRate
      cert.decayRatePositive
  intro δ hδ
  rcases hmajorant δ hδ with ⟨T, hT⟩
  refine ⟨max T 0, ?_⟩
  intro t ht
  have hTt : T ≤ t := le_trans (le_max_left T 0) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  exact lt_of_le_of_lt (cert.cubeL2Mass_le_exp t ht0) (hT t hTt)

/-- A positive pointwise bound on the period cell gives the exact cubic by
quadratic cell-mass majorant. -/
theorem SmoothFrontierEventualCellEnergyCertificate.cubeL3_le_of_cell_bound
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) (M : ℝ) (hM : 0 < M)
    (hBound : ∀ x : RSpace, x ∈ periodCell →
      euclideanNorm3 ((shiftInitial cert.solution t) x) ≤ M) :
    cubeL3Mass cert.solution t ≤ M * cubeL2Mass cert.solution t := by
  unfold cubeL3Mass cubeL2Mass
  calc
    (∫ x in periodCell,
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (3 : ℕ))
        ≤
      ∫ x in periodCell,
        M * (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ) := by
          have hmeas : MeasurableSet periodCell := by
            unfold periodCell
            exact measurableSet_Icc
          apply setIntegral_mono_on
            (cert.integrableCube t ht)
            ((cert.integrableSquare t ht).const_mul M)
            hmeas
          intro x hx
          let r : ℝ := euclideanNorm3 ((shiftInitial cert.solution t) x)
          have hrM : r ≤ M := by
            simpa [r] using hBound x hx
          change r ^ (3 : ℕ) ≤ M * r ^ (2 : ℕ)
          calc
            r ^ (3 : ℕ) = r * r ^ (2 : ℕ) := by ring
            _ ≤ M * r ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hrM (sq_nonneg r)
    _ = M * (∫ x in periodCell,
        (euclideanNorm3 ((shiftInitial cert.solution t) x)) ^ (2 : ℕ)) := by
          rw [integral_const_mul]

/-- The globally assembled cell bound yields the unit-cell cubic-by-quadratic
majorant at every nonnegative time. -/
theorem SmoothFrontierEventualCellEnergyCertificate.cubeL3_le_nonneg
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ M : ℝ, 0 < M ∧
      cubeL3Mass cert.solution t ≤ M * cubeL2Mass cert.solution t := by
  rcases cert.exists_global_cell_bound with ⟨M, hM, hBound⟩
  exact ⟨M, hM,
    cert.cubeL3_le_of_cell_bound t ht M hM (fun x hx => hBound t ht x hx)⟩

/-- The eventual cell-bound certificate gives every exact Methlib small-cube
threshold. -/
theorem SmoothFrontierEventualCellEnergyCertificate.eventuallySmallCube
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀) :
    ∀ (ε : ℝ), 0 < ε →
      ∃ t : ℝ, 0 < t ∧ SmallCubeAt ε ν cert.solution t := by
  intro ε hε
  rcases cert.exists_global_cell_bound with ⟨M, hM, hBound⟩
  let δ : ℝ := (ε * ν.val) ^ (3 : ℕ)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact pow_pos (mul_pos hε ν.property) 3
  have hδM : 0 < δ / M := div_pos hδ hM
  rcases cert.cubeL2MassVanishes (δ / M) hδM with ⟨T, hT⟩
  let t : ℝ := max (max T 0) 1
  have ht : 0 < t := by
    dsimp [t]
    exact lt_of_lt_of_le zero_lt_one (le_max_right (max T 0) 1)
  have ht0 : 0 ≤ t := le_of_lt ht
  have hTt : T ≤ t :=
    le_trans (le_max_left T 0) (le_max_left (max T 0) 1)
  have hL2 : cubeL2Mass cert.solution t < δ / M := hT t hTt
  have hL3 : cubeL3Mass cert.solution t ≤ M * cubeL2Mass cert.solution t :=
    cert.cubeL3_le_of_cell_bound t ht0 M hM (fun x hx => hBound t ht0 x hx)
  have hmul : M * cubeL2Mass cert.solution t < δ := by
    calc
      M * cubeL2Mass cert.solution t < M * (δ / M) :=
        mul_lt_mul_of_pos_left hL2 hM
      _ = δ := by field_simp [ne_of_gt hM]
  refine ⟨t, ht, ?_⟩
  exact ⟨cert.integrableCube t ht0, by
    simpa only [cubeL3Mass, δ] using lt_of_le_of_lt hL3 hmul⟩

/-- Convert the reduced eventual-cell certificate to the already audited decay
certificate. -/
def SmoothFrontierEventualCellEnergyCertificate.toDecayCertificate
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀) :
    FrontierDecayCertificate ν u₀ := by
  exact {
    solution := cert.solution
    globalSolutionWitness := cert.globalSolutionWitness
    eventuallySmallCube := cert.eventuallySmallCube }

/-- Proposition-valued endpoint for the generated decay certificate. -/
theorem SmoothFrontierEventualCellEnergyCertificate.certifiedDecay
    {ν : PositiveViscosity realAnalysis} {u₀ : RInitial}
    (cert : SmoothFrontierEventualCellEnergyCertificate ν u₀) :
    CertifiedFrontierDecayHull ν u₀ := by
  exact ⟨cert.toDecayCertificate⟩

/-- Exact certificate-defined class. -/
def CertifiedSmoothFrontierEventualCellEnergyHull : FrontierPredicate :=
  fun ν u₀ => Nonempty (SmoothFrontierEventualCellEnergyCertificate ν u₀)

/-- The certificate-defined class realizes the audited decay interface. -/
theorem certified_smooth_frontier_eventual_cell_energy_hull_decay_realization :
    FrontierDecayRealization CertifiedSmoothFrontierEventualCellEnergyHull := by
  intro ν u₀ hcert
  rcases hcert with ⟨cert⟩
  exact ⟨cert.toDecayCertificate⟩

/-- Formal closure for the exact eventual-cell certificate class. -/
theorem CERTIFIED_SMOOTH_FRONTIER_EVENTUAL_CELL_ENERGY_HULL_NSE_B
    (ν : PositiveViscosity realAnalysis) (u₀ : RInitial)
    (hcert : CertifiedSmoothFrontierEventualCellEnergyHull ν u₀) :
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
    CertifiedSmoothFrontierEventualCellEnergyHull
    certified_smooth_frontier_eventual_cell_energy_hull_decay_realization
    ν u₀ hcert

/-- External realization interface for the literal smooth frontier hull. -/
def SmoothFrontierEventualCellEnergyRealization (Hull : FrontierPredicate) : Prop :=
  ∀ (ν : PositiveViscosity realAnalysis) (u₀ : RInitial),
    Hull ν u₀ → CertifiedSmoothFrontierEventualCellEnergyHull ν u₀

/-- An eventual-cell realization supplies the audited decay interface. -/
theorem realization_of_smooth_frontier_eventual_cell_energy_realization
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEventualCellEnergyRealization Hull) :
    FrontierDecayRealization Hull := by
  intro ν u₀ hHull
  rcases realize ν u₀ hHull with ⟨cert⟩
  exact ⟨cert.toDecayCertificate⟩

/-- Final implication from the reduced literal realization premise. -/
theorem SMOOTH_FRONTIER_HULL_NSE_B_OF_EVENTUAL_CELL_ENERGY_REALIZATION
    (Hull : FrontierPredicate)
    (realize : SmoothFrontierEventualCellEnergyRealization Hull)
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
    (realization_of_smooth_frontier_eventual_cell_energy_realization Hull realize)
    ν u₀ hHull

end
end FrontierHull
end Fefferman.ConcreteReal.AdjustedB
