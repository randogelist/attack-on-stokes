import EmporerAllDimensions.HerglotzDynamics.Spine.Cube
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The raw dyadic map loses the topology of an unweighted size.
This already happens on the subspace consisting of zero and unit spikes. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Filter Topology

def spike (n : ℕ) : Cube := fun j => if j = n then 1 else 0

theorem spike_tendsto : Tendsto spike atTop (𝓝 (0 : Cube)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  change (0 : Set.Icc (0 : ℝ) 1) = (if j = n then 1 else 0)
  rw [if_neg hn.ne]

theorem spike_profiles_tendsto :
    Tendsto (fun n => cubeMap (spike n)) atTop (𝓝 (cubeMap 0)) :=
  (cubeMap.continuous.tendsto 0).comp spike_tendsto

private theorem size_contradiction {X : Type*} [TopologicalSpace X]
    {v : ℕ → X} {o : X} (ht : Tendsto v atTop (𝓝 o)) {s : X → ℝ}
    (hz : s o = 0) (ho : ∀ n, s (v n) = 1) : ¬ Continuous s := by
  intro hc
  have ht' : Tendsto (fun n => s (v n)) atTop (𝓝 (s o)) := (hc.tendsto o).comp ht
  have he : (fun n => s (v n)) = fun _ => (1 : ℝ) := funext ho
  rw [he, hz] at ht'
  have h : (0 : ℝ) = 1 := tendsto_nhds_unique ht' tendsto_const_nhds
  exact zero_ne_one h

/-- The decoder may be restricted to an arbitrary subspace containing these profiles. -/
theorem no_continuous_spike_readout {V : Set Profiles}
    (h0 : cubeMap 0 ∈ V) (hs : ∀ n, cubeMap (spike n) ∈ V) (read : V → ℝ)
    (hz : read ⟨cubeMap 0, h0⟩ = 0) (ho : ∀ n, read ⟨cubeMap (spike n), hs n⟩ = 1) :
    ¬ Continuous read := by
  have ht : Tendsto (fun n => (⟨cubeMap (spike n), hs n⟩ : V)) atTop
      (𝓝 (⟨cubeMap 0, h0⟩ : V)) := tendsto_subtype_rng.mpr spike_profiles_tendsto
  exact size_contradiction ht hz ho

theorem spike_hasSum (n : ℕ) : HasSum (fun j => (spike n j).val) (1 : ℝ) := by
  refine (hasSum_ite_eq n (1 : ℝ)).congr_fun ?_
  intro j
  by_cases h : j = n <;> simp [spike, h]

/-- Only convergent sums are queried. No value is prescribed for divergent input. -/
theorem no_continuous_total_mass {V : Set Profiles}
    (h0 : cubeMap 0 ∈ V) (hs : ∀ n, cubeMap (spike n) ∈ V) (read : V → ℝ)
    (hr : ∀ (a : Cube) (ha : cubeMap a ∈ V) (r : ℝ),
      HasSum (fun j => (a j).val) r → read ⟨cubeMap a, ha⟩ = r) :
    ¬ Continuous read :=
  no_continuous_spike_readout h0 hs read (hr 0 h0 0 hasSum_zero)
    (fun n => hr (spike n) (hs n) 1 (spike_hasSum n))

/-- Applies to any source whose topology detects the spikes by a continuous size. -/
theorem not_embedding_of_spikes {X : Type*} [TopologicalSpace X]
    {v : ℕ → X} {o : X} {s : X → ℝ} (hc : Continuous s)
    (hz : s o = 0) (ho : ∀ n, s (v n) = 1) {f : X → Profiles}
    (h0 : f o = cubeMap 0) (hs : ∀ n, f (v n) = cubeMap (spike n)) :
    ¬ IsEmbedding f := by
  intro hf
  have ht : Tendsto v atTop (𝓝 o) := by
    apply hf.tendsto_nhds_iff.mpr
    have he : f ∘ v = fun n => cubeMap (spike n) := funext hs
    rw [he, h0]
    exact spike_profiles_tendsto
  exact size_contradiction ht hz ho hc

#print axioms no_continuous_total_mass
#print axioms not_embedding_of_spikes

end EmporerAllDimensions.HerglotzDynamics
end
