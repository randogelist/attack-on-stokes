import MMSMPhysical.LocalNative.Deterministic.PW.main
import MMSMPhysical.RestartGrid.Spine.Limit

/-!
Physical restart on a uniform grid, using the fixed laws and the r15 flows.
For horizon n+1 the grid uses k+1 samples and spacing h = (n+1)/(k+1).
An alarm means that the front is active and the squared charge is at least
1/(512 K h). Each probability below uses the original law on initial data.

The grid limit and the defect formula have no quantum-exclusion hypothesis.
The final reduction isolates the remaining probabilistic estimate.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.RestartGrid
open LocalNative.Deterministic.PW

variable (L : Laws)

def gridMass (i : MMSM.Case) (ν : MMSM.RealViscosity) (n k : ℕ) : ℝ≥0∞ :=
  inside (law L i) (flagged (analysis.nativeFlows i ν) (scale (analysis.solvers i ν)) n k)

def sampleMass (i : MMSM.Case) (ν : MMSM.RealViscosity) (n k j : ℕ) : ℝ≥0∞ :=
  inside (law L i) (alarm (analysis.nativeFlows i ν) (scale (analysis.solvers i ν)) n k j)

/-- A positive fraction of the fixed law survives any prescribed finite time.
The fraction tends to one as the time decreases to zero. -/
theorem finite_time (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    (∀ t : ℝ, 0 < law L i (alive (analysis.nativeFlows i ν) t)) ∧
    Tendsto (fun t => law L i (alive (analysis.nativeFlows i ν) t)) (𝓝[>] 0) (𝓝 1) :=
  ⟨positive_mass (analysis.nativeFlows i ν) (analysis.slabs i ν)
    (analysis.solvers i ν).restart (L i), mass_at_zero (analysis.nativeFlows i ν) (L i)⟩

/-- On each closed physical window, the measured alarm mass converges to
the probability of infinite physical action, including terminal equality. -/
theorem action_limit (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) :
    Tendsto (gridMass L i ν n) atTop
      (𝓝 (law L i {a | (profile analysis.nativeFlows i ν).action ν n a = ∞})) := by
  have hc := CXCore.restart_calibrated (analysis.nativeFlows i ν)
    (analysis.solvers i ν).restart
  rw [(profile analysis.nativeFlows i ν).infinite_eq hc n]
  exact window_limit (analysis.nativeFlows i ν) (analysis.slabs i ν)
    (analysis.solvers i ν) (law L i) n

theorem failure_mass (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) :
    law L i ((profile analysis.nativeFlows i ν).survives n)ᶜ = ⨅ k, gridMass L i ν n k :=
  window_eq_inf (analysis.nativeFlows i ν) (analysis.slabs i ν)
    (analysis.solvers i ν) (law L i) n

/-- Exact defect before taking any zero-defect hypothesis. Mesh refinement
is inside each fixed horizon. The grid events need not be nested. -/
theorem defect_eq (i : MMSM.Case) (ν : MMSM.RealViscosity) :
    law L i (analysis.selected i ν).admittedᶜ = ⨆ n, ⨅ k, gridMass L i ν n k := by
  let U := profile analysis.nativeFlows i ν
  have he : (analysis.selected i ν).admitted = ⋂ n, U.survives n := by
    rw [analysis.trace_eq, (analysis.nativeFlows i ν).regular_eq]
    ext a
    change a ∈ U.regular ↔ a ∈ ⋂ n, U.survives n
    rw [U.regular_iff_windows, mem_iInter]
  have hm : Monotone (fun n => (U.survives n)ᶜ) := by
    intro m n hmn a ha hb
    exact ha (U.survives_antitone hmn hb)
  rw [he, compl_iInter]
  refine (hm.measure_iUnion (μ := law L i)).trans ?_
  exact iSup_congr fun n => failure_mass L i ν n

/-- A direct lower bound at some one-time marginal of every mesh. -/
theorem obstruction (i : MMSM.Case) (ν : MMSM.RealViscosity) (n k : ℕ) :
    ∃ j ∈ Finset.range (k+1),
      law L i ((profile analysis.nativeFlows i ν).survives n)ᶜ ≤
        ((k+1 : ℕ) : ℝ≥0∞) * sampleMass L i ν n k j :=
  one_time_obstruction (analysis.nativeFlows i ν) (analysis.slabs i ν)
    (analysis.solvers i ν) (law L i) n k

/-- Exact criterion using joint alarms, with no change of law. -/
def Vanishing (L : Laws) : Prop :=
  ∀ (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ),
    Tendsto (gridMass L i ν n) atTop (𝓝 0)

theorem iff_cx :
    Vanishing L ↔ CX_quantum_exclusion Data (law L) (profile analysis.nativeFlows) := by
  constructor
  · intro h i ν
    rw [BTierLeanTreeMirror.QUANTUM_EXCLUSION.zeroDefect_iff_horizon_null]
    intro n
    exact tendsto_nhds_unique (action_limit L i ν n) (h i ν n)
  · intro h i ν n
    have hz := (BTierLeanTreeMirror.QUANTUM_EXCLUSION.zeroDefect_iff_horizon_null
      (law L i) ((profile analysis.nativeFlows i ν).action ν)).mp (h i ν) n
    have ht := action_limit L i ν n
    rw [hz] at ht
    exact ht

theorem main : MMSM.MMSM Data (law L) analysis.selected ↔ Vanishing L :=
  (LocalNative.Deterministic.PW.equivalence L).trans (iff_cx L).symm

/-- It suffices to find one mesh per tolerance on which all the single
sample tails beat ε/(k+1). The mesh can depend on i, ν, n and ε. -/
theorem of_sample_tails
    (tail : ∀ (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (ε : ℝ≥0∞),
      0 < ε → ∃ k : ℕ, ∀ j ∈ Finset.range (k+1),
        ((k+1 : ℕ) : ℝ≥0∞) * sampleMass L i ν n k j < ε) :
    MMSM.MMSM Data (law L) analysis.selected := by
  apply (LocalNative.Deterministic.PW.equivalence L).mpr
  intro i ν
  rw [BTierLeanTreeMirror.QUANTUM_EXCLUSION.zeroDefect_iff_horizon_null]
  intro n
  have hc := CXCore.restart_calibrated (analysis.nativeFlows i ν)
    (analysis.solvers i ν).restart
  rw [(profile analysis.nativeFlows i ν).infinite_eq hc n]
  by_contra hn
  obtain ⟨k, hk⟩ := tail i ν n _ (pos_iff_ne_zero.mpr hn)
  obtain ⟨j, hj, hj'⟩ := obstruction L i ν n k
  exact (not_lt_of_ge hj') (hk j hj)

#print axioms MMSMPhysical.RestartGrid.defect_eq
#print axioms MMSMPhysical.RestartGrid.main
#print axioms MMSMPhysical.RestartGrid.of_sample_tails

end MMSMPhysical.RestartGrid
end
