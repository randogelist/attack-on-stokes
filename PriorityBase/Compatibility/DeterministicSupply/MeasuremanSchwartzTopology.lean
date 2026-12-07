import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

open Filter Topology
open scoped SchwartzMap Topology

namespace Measureman

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def compactWeightedJet (k n : ℕ) (f : 𝓢(V,V)) :
    C(OnePoint V, V [×n]→L[ℝ] V) := by
  let g (x : V) := ‖x‖^k • iteratedFDeriv ℝ n f x
  have hcD : Continuous (iteratedFDeriv ℝ n f) := (f.smooth n).continuous_iteratedFDeriv (by norm_cast)
  have hc : Continuous g := (continuous_norm.pow k).smul hcD
  refine OnePoint.continuousMapMk (⟨g, hc⟩ : C(V, V [×n]→L[ℝ] V)) 0 ?_
  rw [coclosedCompact_eq_cocompact]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P := SchwartzMap.seminorm ℝ (k+1) n f
  filter_upwards [(tendsto_norm_cocompact_atTop (E := V)).eventually_gt_atTop (max 1 (P/ε))] with x hx
  change dist (‖x‖^k • iteratedFDeriv ℝ n f x) 0 < ε
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < ‖x‖ := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hx)
  have hεx := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hx)
  apply lt_of_mul_lt_mul_left (a := ‖x‖) _ hpos.le
  have h := f.le_seminorm ℝ (k+1) n x
  rw [pow_succ] at h
  dsimp [P] at hεx
  nlinarith only [h, hεx]

private theorem dist_compactWeightedJet (k n : ℕ) (f g : 𝓢(V,V)) :
    dist (compactWeightedJet k n f) (compactWeightedJet k n g) =
      SchwartzMap.seminorm ℝ k n (f-g) := by
  have he (x : V) :
      dist (compactWeightedJet k n f (x : OnePoint V)) (compactWeightedJet k n g (x : OnePoint V)) =
        ‖x‖^k * ‖iteratedFDeriv ℝ n (f-g : 𝓢(V,V)) x‖ := by
    change dist (‖x‖^k • iteratedFDeriv ℝ n f x) (‖x‖^k • iteratedFDeriv ℝ n g x) = _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 2
    exact (iteratedFDeriv_sub_apply (f.contDiffAt n) (g.contDiffAt n)).symm
  apply le_antisymm
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro x
    induction x using OnePoint.rec with
    | infty => change dist 0 (0 : V [×n]→L[ℝ] V) ≤ _; simpa only [dist_self] using (apply_nonneg (SchwartzMap.seminorm ℝ k n) (f-g))
    | coe x => rw [he]; exact (f-g).le_seminorm ℝ k n x
  · apply SchwartzMap.seminorm_le_bound _ _ _ _ dist_nonneg
    intro x
    rw [← he]
    exact ContinuousMap.dist_apply_le_dist _

/-- Countably many compactified weighted derivatives induce the Schwartz
topology. Each target is a second-countable space of continuous functions. -/
theorem schwartz_secondCountable : SecondCountableTopology 𝓢(V,V) := by
  let J (f : 𝓢(V,V)) (i : ℕ × ℕ) := compactWeightedJet i.1 i.2 f
  let _ : SecondCountableTopology (OnePoint V) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (Module.finrank ℝ V + 1)) (by simp)).isInducing.secondCountableTopology
  let _ (n : ℕ) : FiniteDimensional ℝ (V [×n]→L[ℝ] V) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have hind : IsInducing J := by
    apply isInducing_iff_nhds.mpr
    intro f
    let L := Filter.comap J (𝓝 (J f))
    have hj : Tendsto J L (𝓝 (J f)) := tendsto_comap
    have hc : Continuous J := by
      apply continuous_pi
      intro i
      apply continuous_iff_continuousAt.mpr
      intro g
      apply (Metric.tendsto_nhds (u := fun a => J a i)).mpr
      intro ε hε
      have hh := ((schwartz_withSeminorms ℝ V V).tendsto_nhds id g).mp tendsto_id i ε hε
      simpa only [J, dist_compactWeightedJet, schwartzSeminormFamily, id_eq] using hh
    refine le_antisymm (hc.tendsto f).le_comap ?_
    change Tendsto id L (𝓝 f)
    apply ((schwartz_withSeminorms ℝ V V).tendsto_nhds id f).mpr
    intro i ε hε
    have hh := (Metric.tendsto_nhds (u := fun a => J a i)).mp (tendsto_pi_nhds.mp hj i) ε hε
    simpa only [J, dist_compactWeightedJet, schwartzSeminormFamily, id_eq] using hh
  exact hind.secondCountableTopology

end Measureman

#print axioms Measureman.schwartz_secondCountable
