import SingularClosure.GalerkinCoefficientCompactness
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! The finite-dimensional spherical Galerkin solution depends continuously on
its initial Fourier modes at each forward time. This gives joint measurability
even when the datum is supplied on a measurable parameter space. -/

set_option autoImplicit false

open Set Metric Filter MeasureTheory SingularClosure
open scoped NNReal Topology ContDiff

namespace AttackOnStokes.XRegular
noncomputable section

private def stateEnergy (N : ℕ) (z : FiniteGalerkinState N) : ℝ :=
  coefficientEnergy N (extendFiniteState N z)

private theorem continuous_stateEnergy (N : ℕ) : Continuous (stateEnergy N) := by
  unfold stateEnergy coefficientEnergy
  apply continuous_finsetSum
  intro k hk
  apply continuous_finsetSum
  intro i hi
  exact Complex.continuous_normSq.comp (contDiff_extendFiniteState_apply N k i).continuous

private abbrev state {ν : ℝ} {a : Field} {N : ℕ} (g : GalerkinSolution ν a N)
    (t : ℝ) : FiniteGalerkinState N :=
  restrictFiniteState N (g.coeff t)

private theorem mem_stateBall {ν : ℝ} (hν : 0 ≤ ν) {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {E t : ℝ} (hE : stateEnergy N (state g 0) ≤ E)
    (ht : 0 ≤ t) : state g t ∈ closedBall 0 (Real.sqrt E) := by
  have he : coefficientEnergy N (g.coeff 0) ≤ E := by
    simpa only [stateEnergy, state, g.extend_restrict_coeff 0 (le_refl 0)] using hE
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro k
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le ((coefficient_norm_sq_le_energy N _ k.property i).trans
    ((g.coefficientEnergy_le_initial hν ht).trans he))

private theorem stateEstimate {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) (E : ℝ) :
    ∃ K : ℝ≥0, ∀ {a b : Field} (g : GalerkinSolution ν a N) (f : GalerkinSolution ν b N),
      stateEnergy N (state g 0) ≤ E → stateEnergy N (state f 0) ≤ E →
      ∀ t : ℝ≥0, dist (state g t) (state f t) ≤
        dist (state g 0) (state f 0) * Real.exp (K * (t : ℝ)) := by
  let s := closedBall (0 : FiniteGalerkinState N) (Real.sqrt E)
  have hc : ContDiff ℝ 1 (finiteGalerkinRhs ν N) :=
    (contDiff_finiteGalerkinRhs ν N).of_le (by norm_num)
  obtain ⟨K, hK⟩ := (hc.contDiffOn (s := s)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K, ?_⟩
  intro a b g f hg hf t
  have est := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => finiteGalerkinRhs ν N) (s := fun _ => s)
    (a := 0) (b := (t : ℝ)) (fun _ _ => hK)
    (g.finite_continuousOn.mono (fun _ hu => hu.1))
    (fun u hu => (g.finite_hasDerivWithinAt hu.1).mono (fun _ hw => hu.1.trans hw))
    (fun _ hu => mem_stateBall hν g hg hu.1)
    (f.finite_continuousOn.mono (fun _ hu => hu.1))
    (fun u hu => (f.finite_hasDerivWithinAt hu.1).mono (fun _ hw => hu.1.trans hw))
    (fun _ hu => mem_stateBall hν f hf hu.1)
    (le_refl _) (t : ℝ) ⟨t.property, le_rfl⟩
  simpa only [sub_zero] using est

/-- At fixed forward time the state depends continuously on the finite initial
coefficient vector, with arbitrary topological parameter space. -/
theorem continuous_galerkinState {α : Type*} [TopologicalSpace α] {ν : ℝ}
    (hν : 0 ≤ ν) {N : ℕ} {datum : α → Field}
    (g : ∀ a, GalerkinSolution ν (datum a) N)
    (hinit : Continuous (fun a => restrictFiniteState N ((g a).coeff 0))) (t : ℝ≥0) :
    Continuous (fun a => restrictFiniteState N ((g a).coeff (t : ℝ))) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let E := stateEnergy N (state (g a) 0) + 1
  have hE : stateEnergy N (state (g a) 0) < E := by
    dsimp [E]
    linarith
  have hnear : ∀ᶠ b in 𝓝 a, stateEnergy N (state (g b) 0) < E :=
    ((continuous_stateEnergy N).comp hinit).continuousAt.eventually_lt continuousAt_const hE
  obtain ⟨K, hK⟩ := stateEstimate hν N E
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun b => dist (state (g b) 0) (state (g a) 0) *
    Real.exp (K * (t : ℝ))) (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ?_
  · filter_upwards [hnear] with b hb
    exact hK (g b) (g a) hb.le hE.le t
  · have hlim := (tendsto_iff_dist_tendsto_zero.mp (hinit.tendsto a)).mul_const
        (Real.exp (K * (t : ℝ)))
    simpa using hlim

/-- Joint measurability of the actual spherical Galerkin coefficient state in
a measurable datum and nonnegative time. -/
theorem measurable_galerkinState {α : Type*} [m : MeasurableSpace α] {ν : ℝ}
    (hν : 0 ≤ ν) {N : ℕ} {datum : α → Field}
    (g : ∀ a, GalerkinSolution ν (datum a) N)
    (hinit : Measurable (fun a => restrictFiniteState N ((g a).coeff 0))) :
    Measurable (fun p : α × ℝ≥0 => restrictFiniteState N ((g p.1).coeff (p.2 : ℝ))) := by
  let z := fun a => state (g a) 0
  let : TopologicalSpace α := TopologicalSpace.induced z inferInstance
  have hz : Continuous z := continuous_induced_dom
  let : OpensMeasurableSpace α := ⟨by
    change @borel α (.induced z _) ≤ m
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact measurable_iff_comap_le.mp hinit⟩
  have hu : Measurable (Function.uncurry (fun (t : ℝ≥0) (a : α) => state (g a) t)) :=
    measurable_uncurry_of_continuous_of_measurable
      (ι := ℝ≥0) (α := α) (β := FiniteGalerkinState N)
      (fun a => (g a).finite_continuousOn.comp_continuous continuous_subtype_val
        (fun t => t.property))
      (fun t => (continuous_galerkinState hν g hz t).measurable)
  exact hu.comp measurable_swap

#print axioms measurable_galerkinState

/-- The finite energy estimate controls nearby initial states uniformly on bounded time
intervals. Consequently the native Galerkin state is jointly continuous in datum and time. -/
theorem continuous_galerkinState_joint {P : Type*} [TopologicalSpace P] {ν : ℝ}
    (hν : 0 ≤ ν) {N : ℕ} {datum : P → Field}
    (g : ∀ a, GalerkinSolution ν (datum a) N)
    (hinit : Continuous (fun a => restrictFiniteState N ((g a).coeff 0))) :
    Continuous (fun p : P × ℝ≥0 => restrictFiniteState N ((g p.1).coeff (p.2 : ℝ))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let E := stateEnergy N (state (g p.1) 0) + 1
  have hE : stateEnergy N (state (g p.1) 0) < E := lt_add_one _
  have near : ∀ᶠ q : P × ℝ≥0 in 𝓝 p, stateEnergy N (state (g q.1) 0) < E :=
    (((continuous_stateEnergy N).comp hinit).comp continuous_fst).continuousAt.eventually_lt
      continuousAt_const hE
  obtain ⟨K, hK⟩ := stateEstimate hν N E
  have htime : Continuous (fun t : ℝ≥0 => state (g p.1) t) :=
    (g p.1).finite_continuousOn.comp_continuous continuous_subtype_val (fun t => t.property)
  have he : Continuous (fun q : P × ℝ≥0 => Real.exp ((K : ℝ) * (q.2 : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun q : P × ℝ≥0 =>
      dist (state (g q.1) 0) (state (g p.1) 0) * Real.exp ((K : ℝ) * (q.2 : ℝ)) +
        dist (state (g p.1) q.2) (state (g p.1) p.2))
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [near] with q hq
    have bound := hK (g q.1) (g p.1) hq.le hE.le q.2
    exact (dist_triangle (state (g q.1) q.2) (state (g p.1) q.2) (state (g p.1) p.2)).trans
      (add_le_add bound le_rfl)
  · have hi := tendsto_iff_dist_tendsto_zero.mp ((hinit.comp continuous_fst).tendsto p)
    have ht := tendsto_iff_dist_tendsto_zero.mp ((htime.comp continuous_snd).tendsto p)
    simpa [Function.comp_def] using (hi.mul (he.tendsto p)).add ht

#print axioms continuous_galerkinState_joint

end
end AttackOnStokes.XRegular
