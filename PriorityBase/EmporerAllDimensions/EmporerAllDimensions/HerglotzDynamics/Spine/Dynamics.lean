import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Hausdorff

/-!
Countably many continuous real observations recover the original topology.
Conjugacy is on the embedded range with its subspace topology.
-/
set_option autoImplicit false

namespace EmporerAllDimensions.HerglotzDynamics

open Topology

/-- Urysohn metrization followed by the Hilbert cube embedding. -/
theorem cube_embedding (X : Type*) [TopologicalSpace X] [T3Space X]
    [TopologicalSpace.SecondCountableTopology X] :
    ∃ f : X → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding f := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)

variable {Y : Type*} [TopologicalSpace Y]

/-- Compactness of the entire cube gives continuity of the inverse on
the image, even for a noncompact state space. -/
theorem through_cube (X : Type*) [TopologicalSpace X] [T3Space X]
    [TopologicalSpace.SecondCountableTopology X] [T2Space Y]
    {H : (ℕ → Set.Icc (0 : ℝ) 1) → Y} (hc : Continuous H)
    (hi : Function.Injective H) :
    ∃ f : X → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding f ∧ IsEmbedding (H ∘ f) := by
  obtain ⟨f, hf⟩ := cube_embedding X
  exact ⟨f, hf, (hc.isClosedEmbedding hi).isEmbedding.comp hf⟩

variable {X : Type*} [TopologicalSpace X]

/-- A continuous self-map and all forward iterates in the encoded state space. -/
theorem range_dynamics {f : X → Y} (hf : IsEmbedding f)
    (T : X → X) (hT : Continuous T) :
    ∃ S : Set.range f → Set.range f, Continuous S ∧
      (∀ x, S (hf.toHomeomorph x) = hf.toHomeomorph (T x)) ∧
      ∀ (n : ℕ) (x : X), S^[n] (hf.toHomeomorph x) = hf.toHomeomorph (T^[n] x) := by
  let e := hf.toHomeomorph
  let S : Set.range f → Set.range f := e ∘ T ∘ e.symm
  have hs (x : X) : S (e x) = e (T x) := by
    change e (T (e.symm (e x))) = e (T x)
    rw [e.symm_apply_apply]
  refine ⟨S, e.continuous.comp (hT.comp e.symm.continuous), hs, ?_⟩
  intro n x
  change S^[n] (e x) = e (T^[n] x)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hs]

/-- Joint continuity is preserved for a parameterized family. -/
theorem range_family {P : Type*} [TopologicalSpace P] {f : X → Y} (hf : IsEmbedding f)
    (T : P → X → X) (hT : Continuous (fun p : P × X => T p.1 p.2)) :
    ∃ S : P → Set.range f → Set.range f,
      Continuous (fun p : P × Set.range f => S p.1 p.2) ∧
      ∀ t x, S t (hf.toHomeomorph x) = hf.toHomeomorph (T t x) := by
  let e := hf.toHomeomorph
  refine ⟨fun t y => e (T t (e.symm y)), ?_, ?_⟩
  · have hc : Continuous (fun p : P × Set.range f => (p.1, e.symm p.2)) :=
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
    exact e.continuous.comp (hT.comp hc)
  · intro t x
    change e (T t (e.symm (e x))) = e (T t x)
    rw [e.symm_apply_apply]

end EmporerAllDimensions.HerglotzDynamics
