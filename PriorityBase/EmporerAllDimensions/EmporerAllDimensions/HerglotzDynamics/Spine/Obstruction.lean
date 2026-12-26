import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Finite linear observations and locally compact intermediate spaces.

Linear observations have collisions through every point of an open set,
even for a discontinuous decoder. For continuous nonlinear encoders and
decoders, a compact neighbourhood of the encoded point is already fatal.
-/
set_option autoImplicit false

namespace EmporerAllDimensions.HerglotzDynamics

open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]

section LinearObservations

variable [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

theorem exists_kernel_vector (hE : ¬ FiniteDimensional ℝ E) (f : E →ₗ[ℝ] F) :
    ∃ v : E, v ≠ 0 ∧ f v = 0 := by
  by_contra hn
  apply hE
  apply FiniteDimensional.of_injective f
  intro a b hab
  by_contra hne
  exact hn ⟨a - b, sub_ne_zero.mpr hne, by rw [map_sub, hab, sub_self]⟩

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Every neighbourhood contains a second point with exactly the same observations. -/
theorem same_observation_near (hE : ¬ FiniteDimensional ℝ E) (f : E →ₗ[ℝ] F)
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ≠ x ∧ f y = f x := by
  obtain ⟨v, hv, hf⟩ := exists_kernel_vector hE f
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : (fun t : ℝ => x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨t, ht, htb⟩ := exists_between hab.2
  have htmem : t ∈ Set.Ioo a b := ⟨hab.1.trans ht, htb⟩
  refine ⟨x + t • v, hsub htmem, ?_, ?_⟩
  · intro he
    have hz : t • v = 0 := add_left_cancel (he.trans (add_zero x).symm)
    apply hv
    have he' := congrArg (fun z : E => t⁻¹ • z) hz
    change t⁻¹ • t • v = t⁻¹ • (0 : E) at he'
    rwa [← mul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_zero] at he'
  · rw [map_add, map_smul, hf, smul_zero, add_zero]

theorem not_injOn_open (hE : ¬ FiniteDimensional ℝ E) (f : E →ₗ[ℝ] F)
    {U : Set E} (ho : IsOpen U) (hne : U.Nonempty) :
    ¬ Set.InjOn f U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyx, he⟩ := same_observation_near hE f (ho.mem_nhds hx)
  exact fun hi => hyx (hi hy hx he)

/-- Arbitrary postprocessing can be absorbed into the decoder. -/
theorem no_decoder_on_open (hE : ¬ FiniteDimensional ℝ E) (f : E →ₗ[ℝ] F)
    {U : Set E} (ho : IsOpen U) (hne : U.Nonempty) (decode : F → E) :
    ¬ ∀ x ∈ U, decode (f x) = x := by
  intro h
  apply not_injOn_open hE f ho hne
  intro x hx y hy he
  exact (h x hx).symm.trans ((congrArg decode he).trans (h y hy))

end LinearObservations

section TopologicalObstruction

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable [TopologicalSpace F] [WeaklyLocallyCompactSpace F]

/-- Riesz's theorem rules out even nonlinear continuous local reconstruction
through a weakly locally compact space. Neither map is required to be linear. -/
theorem no_continuous_recovery (hE : ¬ FiniteDimensional ℝ E)
    {encode : E → F} {decode : F → E} (he : Continuous encode) (hd : Continuous decode)
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ¬ ∀ y ∈ U, decode (encode y) = y := by
  intro h
  obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds (encode x)
  have hn : decode '' K ∈ 𝓝 x := by
    have hp : encode ⁻¹' K ∈ 𝓝 x := he.continuousAt.preimage_mem_nhds hk
    apply Filter.mem_of_superset (Filter.inter_mem hU hp)
    intro y hy
    exact ⟨encode y, hy.2, h y hy.1⟩
  letI : LocallyCompactSpace E :=
    (hK.image hd).locallyCompactSpace_of_mem_nhds_of_addGroup hn
  exact hE (FiniteDimensional.of_locallyCompactSpace ℝ)

end TopologicalObstruction

#print axioms not_injOn_open
#print axioms no_continuous_recovery

end EmporerAllDimensions.HerglotzDynamics
