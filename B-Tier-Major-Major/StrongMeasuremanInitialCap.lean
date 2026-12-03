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

private theorem initial_bounds_with_cap (W : Sample → ℝ) (hW : Measurable W) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : ℕ) (E : Set Sample), MeasurableSet E ∧ 1 - ε < standardLaw.real E ∧
      ∀ ω ∈ E, W ω ≤ F ∧ ∀ (ν : ℝ) (hν : 0 < ν) (n : ℕ),
        let a := datum ω
        ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖^2 ≤ F ∧
        highOrderEnergy 3 (n+1) ((canonicalFamily ν hν a n).coeff 0) ≤ F ∧
        canonicalD ν hν a n 0 ≤ F := by
  let cap (ω : Sample) := max (W ω) (max (initialEnergy 2 (datum ω))
    (max (initialEnergy 3 (datum ω)) (initialEnergy 1 (datum ω))))
  have hm (m : ℕ) : Measurable (fun ω => initialEnergy m (datum ω)) :=
    (measurable_initialEnergy m).comp measurable_synthesis
  have hc : Measurable cap := hW.max ((hm 2).max ((hm 3).max (hm 1)))
  have hl := tendsto_budget_tail standardLaw (fun ω => ENNReal.ofReal (cap ω)) hc.ennreal_ofReal
  simp only [ENNReal.ofReal_ne_top, Set.setOf_false, measureReal_empty] at hl
  obtain ⟨F, hF⟩ := (hl.eventually (eventually_lt_nhds hε)).exists
  let E := {ω | ENNReal.ofReal (cap ω) ≤ (F : ℝ≥0∞)}
  have hmE : MeasurableSet E := measurableSet_le hc.ennreal_ofReal measurable_const
  refine ⟨F, E, hmE, ?_, ?_⟩
  · have heq : Eᶜ = {ω | (F : ℝ≥0∞) < ENNReal.ofReal (cap ω)} := by ext; simp [E]
    rw [← heq, measureReal_compl hmE, probReal_univ] at hF
    linarith
  · intro ω hω
    have hcap : cap ω ≤ (F : ℝ) := by
      have hh : ENNReal.ofReal (cap ω) ≤ ENNReal.ofReal (F : ℝ) := by simpa [E] using hω
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg F)).mp hh
    refine ⟨(le_max_left _ _).trans hcap, ?_⟩
    intro ν hν n
    have henergies := (le_max_right _ _).trans hcap
    let a := datum ω
    let g := canonicalFamily ν hν a n
    have h₃ : initialEnergy 3 a ≤ F :=
      (le_max_left _ _).trans ((le_max_right _ _).trans henergies)
    have h₁ : initialEnergy 1 a ≤ F :=
      (le_max_right _ _).trans ((le_max_right _ _).trans henergies)
    refine ⟨(le_max_left _ _).trans henergies, (g.highOrderEnergy_initial_le a.property 3).trans h₃, ?_⟩
    have h := (g.highOrderEnergy_initial_le a.property 1).trans h₁
    rw [highOrderEnergy_eq_sobolev_norm_sq, finiteSobolev_H1_norm_sq] at h
    exact (le_add_of_nonneg_left (coefficientEnergy_nonneg _ _)).trans h

/-- A measurable set of original draws of arbitrarily high fixed-law mass
supplies one cap for all three initial-energy tests, at every cutoff and viscosity. -/
theorem initial_bounds_high_mass (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : ℕ) (E : Set Sample), MeasurableSet E ∧ 1 - ε < standardLaw.real E ∧
      ∀ ω ∈ E, ∀ (ν : ℝ) (hν : 0 < ν) (n : ℕ),
        let a := datum ω
        ‖smoothDatumSobolev 2 a.val a.property.smooth a.property.periodic‖^2 ≤ F ∧
        highOrderEnergy 3 (n+1) ((canonicalFamily ν hν a n).coeff 0) ≤ F ∧
        canonicalD ν hν a n 0 ≤ F := by
  obtain ⟨F, E, hm, hmass, h⟩ := initial_bounds_with_cap (fun _ => 0) measurable_const ε hε
  exact ⟨F, E, hm, hmass, fun ω hω => (h ω hω).2⟩

/-- For any tolerance, first select a common set of draws and a horizon cap.
After choosing a finite observed-action bound, one resolution works for every
draw in that set. An observation at or beyond the draw's own QFB time then
controls its original-time budget at every finer cutoff. The cap allows a
full unit of padding beyond the original time. -/
theorem resolved_observation_controls_budget (ν : ℝ) (hν : 0 < ν) (ε : ℝ) (hε : 0 < ε) :
    ∃ (H : ℕ) (E : Set Sample), MeasurableSet E ∧ 1 - ε < standardLaw.real E ∧
      (∀ ω ∈ E, torusQFBWindow ν (datum ω) + 1 ≤ H) ∧
      ∀ M : ℝ, 0 ≤ M → ∃ N : ℕ, ∀ ω ∈ E, ∀ n ≥ N, ∀ T : ℝ,
        torusQFBWindow ν (datum ω) ≤ T → T ≤ H →
        action (torusDensity ν hν (datum ω)) T n ≤ ENNReal.ofReal M →
        ∀ l ≥ n, torusBudgetAction ν hν l (datum ω) ≤ ENNReal.ofReal (8*H/ν^3 + 8*M) := by
  have hw := measurable_torusQFBWindow ν datum
    (fun x => (measurable_periodicCodeDatum_eval x).comp measurable_synthesis)
  obtain ⟨H, E, hmE, hmass, hc⟩ :=
    initial_bounds_with_cap (fun ω => torusQFBWindow ν (datum ω) + 1) (hw.add measurable_const) ε hε
  refine ⟨H, E, hmE, hmass, fun ω hω => (hc ω hω).1, ?_⟩
  intro M hM
  obtain ⟨B,C₂,K₂,C₃,K₃,Cₑ,hB,hC₂,hK₂,hC₃,hK₃,hCₑ,hr⟩ := observed_action_all_finer
  let V (C K t : ℝ) := (H : ℝ) * Real.exp (2*ν*t + K/ν*(4*H*Real.exp (C*M)/ν))
  let P (t : ℝ) := 6 * Real.sqrt latticeSobolevConstant * Real.sqrt (V C₃ K₃ t)
  let A (t : ℝ) := Cₑ/ν^3 + 24*(P t)^2/ν
  let Q (t : ℝ) := 1 + H + (2/ν)*B*(V C₂ K₂ t)^2
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * Q H * Real.exp ((A H + 1) * H))
  refine ⟨N, ?_⟩
  intro ω hω n hn T ht hTH hp l hl
  have hT : 0 ≤ T := by
    apply le_trans _ ht
    rw [torusQFBWindow_eq]
    positivity
  have hV (C K : ℝ) : V C K T ≤ V C K H := by unfold V; gcongr
  have hP : P T ≤ P H := by unfold P; gcongr; exact hV _ _
  have hA : A T ≤ A H := by
    have := show 0 ≤ P T by dsimp [P]; positivity
    unfold A
    gcongr
  have hQ : Q T ≤ Q H := by
    have := show 0 ≤ V C₂ K₂ T by dsimp [V]; positivity
    unfold Q
    gcongr
    exact hV _ _
  have hfac : Real.exp ((A T+1)*T) ≤ Real.exp ((A H+1)*H) := by
    have : 0 ≤ A T+1 := by dsimp [A]; positivity
    gcongr
  have hconst : 2 * Q T * Real.exp ((A T + 1)*T) ≤ (n : ℝ) := by
    refine le_trans ?_ (hN.trans (by exact_mod_cast hn))
    have := show 0 ≤ Q H by dsimp [Q]; positivity
    gcongr
  have hev : (n : ℝ) ≤ cutoffEigenvalue n := by
    unfold cutoffEigenvalue
    push_cast
    have hπ : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
    have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg ((n : ℝ)+1)), sq_nonneg (n : ℝ)]
  obtain ⟨h₂,h₃,hD⟩ := (hc ω hω).2 ν hν n
  have hh := hr ν hν (datum ω) n hT hM (Nat.cast_nonneg H) h₂ h₃ hD hp
  have hres : 2*(Q T/cutoffEigenvalue n)*Real.exp ((A T+1)*T) ≤ 1 := by
    have he : 0 < cutoffEigenvalue n := by unfold cutoffEigenvalue; positivity
    apply (mul_le_mul_iff_left₀ he).mp
    field_simp
    linarith [hconst.trans hev]
  have hbudget := ((hh hres l hl).2 _ ht)
  apply hbudget.trans
  apply ENNReal.ofReal_le_ofReal
  gcongr

end
end StrongMeasureman.TorusGaussian
