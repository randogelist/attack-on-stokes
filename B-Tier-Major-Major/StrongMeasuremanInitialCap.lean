import StrongMeasuremanFixedLaw
import StrongMeasuremanCutoffStability

/-! Initial Sobolev bounds for the resolved cutoff test under the fixed torus law. -/
namespace StrongMeasureman.TorusGaussian

open Set Filter MeasureTheory Measureman SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal Topology

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

private def initialEnergy (m : ℕ) (a : SmoothDatum) : ℝ :=
  ‖smoothDatumSobolev m a.val a.property.smooth a.property.periodic‖ ^ 2

private theorem measurable_initialEnergy (m : ℕ) :
    Measurable (fun z => initialEnergy m (periodicCodeDatum z)) := by
  unfold initialEnergy
  simp_rw [torusSobolev_norm_sq, smoothDatumSobolev_coeff]
  apply Measurable.tsum
  intro ki
  have hc := continuous_datumFourierCoeff periodicCodeDatum continuous_periodicCodeDatum_joint ki.1 ki.2
  exact (measurable_const.mul hc.norm.measurable).pow_const 2

/-- A measurable set of original draws of arbitrarily high fixed-law mass
supplies one cap for all three initial-energy tests, at every cutoff and viscosity. -/
theorem initial_bounds_high_mass (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : ℕ) (E : Set Sample), MeasurableSet E ∧ 1 - ε < standardLaw.real E ∧
      ∀ ω ∈ E, ∀ (ν : ℝ) (hν : 0 < ν) (n : ℕ),
        let a := datum ω
        ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖^2 ≤ F ∧
        highOrderEnergy 3 (n+1) ((canonicalFamily ν hν a n).coeff 0) ≤ F ∧
        canonicalD ν hν a n 0 ≤ F := by
  let cap (ω : Sample) := max (initialEnergy 2 (datum ω))
    (max (initialEnergy 3 (datum ω)) (initialEnergy 1 (datum ω)))
  have hm (m : ℕ) : Measurable (fun ω => initialEnergy m (datum ω)) :=
    (measurable_initialEnergy m).comp measurable_synthesis
  have hc : Measurable cap := (hm 2).max ((hm 3).max (hm 1))
  have hl := tendsto_budget_tail standardLaw (fun ω => ENNReal.ofReal (cap ω)) hc.ennreal_ofReal
  simp only [ENNReal.ofReal_ne_top, Set.setOf_false, measureReal_empty] at hl
  obtain ⟨F, hF⟩ := (hl.eventually (eventually_lt_nhds hε)).exists
  let E := {ω | ENNReal.ofReal (cap ω) ≤ (F : ℝ≥0∞)}
  have hmE : MeasurableSet E := measurableSet_le hc.ennreal_ofReal measurable_const
  refine ⟨F, E, hmE, ?_, ?_⟩
  · have heq : Eᶜ = {ω | (F : ℝ≥0∞) < ENNReal.ofReal (cap ω)} := by ext; simp [E]
    rw [← heq, measureReal_compl hmE, probReal_univ] at hF
    linarith
  · intro ω hω ν hν n
    have hcap : cap ω ≤ (F : ℝ) := by
      have hh : ENNReal.ofReal (cap ω) ≤ ENNReal.ofReal (F : ℝ) := by simpa [E] using hω
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg F)).mp hh
    let a := datum ω
    let g := canonicalFamily ν hν a n
    have h₃ : initialEnergy 3 a ≤ F :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hcap)
    have h₁ : initialEnergy 1 a ≤ F :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hcap)
    refine ⟨(le_max_left _ _).trans hcap, (g.highOrderEnergy_initial_le a.property 3).trans h₃, ?_⟩
    have h := (g.highOrderEnergy_initial_le a.property 1).trans h₁
    rw [highOrderEnergy_eq_sobolev_norm_sq, finiteSobolev_H1_norm_sq] at h
    exact (le_add_of_nonneg_left (coefficientEnergy_nonneg _ _)).trans h

end
end StrongMeasureman.TorusGaussian
