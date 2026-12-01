import Spine.M07.Closure
import Spine.M05.SpectralProvider
import Spine.M02.CriticalFixedPoint
import Spine.M02.HeatBudgetAdmission

/-! Seven-edge conditional package, v0.3.0.
The direct finite-Gram route, finite spectral provider, and two critical
admission routes are alternative sufficient witnesses. No coverage premise
asserts GGH itself. The actual Sobolev graph, critical-to-safe lift,
modified-flow readout and all-datum witness coverage remain obligations. -/
namespace AttackOnStokes
noncomputable section

variable {A C X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]

/-- Actual modified-trajectory witness, with the physical readout
implication explicitly retained. The scalar budget lemmas discharge
the cutoff condition; they do not supply a trajectory. -/
structure HeatBudgetReadoutWitness (graph : X → Y) (y : Y) where
  trajectory : X
  radiusSq : ℝ
  radius_pos : 0 < radiusSq
  budget : ℝ → ℝ
  paid : ℝ → ℝ
  weight : ℝ → ℝ
  errorSq : ℝ → ℝ
  initial : heatBudgetGauge radiusSq (budget 0) ≤ 1
  paid_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ paid t
  budget_law : ∀ t : ℝ, 0 ≤ t → budget t + paid t ≤ budget 0
  weight_ge_one : ∀ t : ℝ, 0 ≤ t → 1 ≤ weight t
  error_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ errorSq t
  error_budget : ∀ t : ℝ, 0 ≤ t → weight t * errorSq t ≤ budget t
  readout : (∀ t : ℝ, 0 ≤ t → errorSq t ≤ radiusSq) → graph trajectory = y

theorem heatBudgetReadout_targetHit (graph : X → Y) (y : Y)
    (w : HeatBudgetReadoutWitness graph y) : ∃ u : X, graph u = y := by
  refine ⟨w.trajectory, w.readout ?_⟩
  have hi := heatBudget_forwardInvariant w.radiusSq w.budget w.paid
    w.radius_pos w.initial w.paid_nonneg w.budget_law
  intro t ht
  exact heatBudget_error_inside w.radiusSq (w.budget t) (w.weight t) (w.errorSq t)
    w.radius_pos (w.weight_ge_one t ht) (w.error_nonneg t ht)
    (w.error_budget t ht) (hi t ht)

/-- Per-datum coverage is the one genuinely new all-datum premise.
It may use different certified witness routes for different data. -/
def GGHConditionalCoverage (graph : X → Y) (target : A → Y)
    (Q : C →L[ℝ] (C →L[ℝ] C)) (heat : A → C) : Prop :=
  ∀ a : A,
    (∃ (seed : X) (U : ℝ → X) (libs : ℕ → TangentLibrary X),
      IsCandidateOneNormalFlow graph (target a) seed U ∧
      (CandidateOneFiniteGramPremise graph (target a) U libs ∨
       CandidateOneSpectralTailPremise graph (target a) U libs)) ∨
    CriticalResponseWitness Q (heat a) ∨
    Nonempty (HeatBudgetReadoutWitness graph (target a))

/-- Actual conditional assembly of all three route families at a fixed
native graph context. Uniqueness and critical-to-safe calibration must
be proved by the physical NSE adapters. -/
theorem conditionalPackage_GGHAt (graph : X → Y) (target : A → Y)
    (Q : C →L[ℝ] (C →L[ℝ] C)) (heat : A → C)
    (hg : ContDiff ℝ 2 graph)
    (hlift : ∀ a u, criticalDuhamelGraph Q u = heat a →
      ∃ v : X, graph v = target a)
    (huniq : ∀ a x z, graph x = target a → graph z = target a → x = z)
    (hcover : GGHConditionalCoverage graph target Q heat) :
    GGHAt graph target := by
  intro a
  have hex : ∃ x : X, graph x = target a := by
    rcases hcover a with hn | ho
    · obtain ⟨seed, U, libs, hf, hp⟩ := hn
      have hfinite : CandidateOneFiniteGramPremise graph (target a) U libs := by
        rcases hp with hd | hs
        · exact hd
        · exact finiteGram_of_spectralTail graph (target a) U libs hs
      exact finiteGramCoercivity_targetHit graph (target a) seed U libs hg hf hfinite
    · rcases ho with hc | ⟨hw⟩
      · obtain ⟨u, hu⟩ := criticalResponse_targetHit Q (heat a) hc
        exact hlift a u hu
      · exact heatBudgetReadout_targetHit graph (target a) hw
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, hx, fun z hz => huniq a z x hz hx⟩

/-- Family-level package theorem. The hypotheses are all explicit, and
the context carrier is still required to be calibrated to actual NSE. -/
theorem allContextsConditionalPackage_imply_GGH
    {I : Type*} {A X Y : I → Type*}
    (graph : (i : I) → X i → Y i)
    (target : (i : I) → A i → Y i)
    (perContext : ∀ i, GGHAt (graph i) (target i)) :
    GGH graph target := by
  exact perContext

end
end AttackOnStokes
