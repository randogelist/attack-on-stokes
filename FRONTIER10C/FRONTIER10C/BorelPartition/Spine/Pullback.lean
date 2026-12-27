import FRONTIER10C.BorelPartition.Spine.Statements

/-! Countable alphabets pull back along closed embeddings. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- On the pullback of a countable-alphabet set, the embedding factors
through a second-countable product. A countable dense subset then
realizes every input symbol, since each single-coordinate test is open. -/
theorem countableAlphabet_preimage {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    {E : Set (ℕ → I)} {f : (ℕ → I) → (ℕ → I)}
    (hf : Topology.IsClosedEmbedding f) (hE : CountableAlphabet E) :
    CountableAlphabet (f ⁻¹' E) := by
  obtain ⟨A, hA, hEA⟩ := hE
  letI : Countable ↥A := hA.to_subtype
  letI : SecondCountableTopology ↥A := by
    apply (isTopologicalBasis_singletons ↥A).secondCountableTopology
    refine (Set.countable_range (fun a : ↥A => ({a} : Set ↥A))).mono ?_
    rintro t ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  let S : Set (ℕ → I) := f ⁻¹' E
  let g : ↥S → (ℕ → ↥A) := fun x n => ⟨f x.val n, hEA (f x.val) x.property n⟩
  let j : (ℕ → ↥A) → (ℕ → I) := fun y n => (y n).val
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.piMap (ι := ℕ) (A := fun _ => ↥A) (B := fun _ => I)
      (f := fun _ => (Subtype.val : ↥A → I)) (fun _ => Topology.IsEmbedding.subtypeVal)
  have hg : Topology.IsEmbedding g := by
    apply (hj.of_comp_iff (f := g)).mp
    exact hf.isEmbedding.comp (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ S))
  letI : SecondCountableTopology ↥S := hg.secondCountableTopology
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense ↥S
  let ev : ℕ → ↥S → I := fun n x => x.val n
  refine ⟨⋃ n : ℕ, ev n '' D, Set.countable_iUnion (fun n => hD.image (ev n)), ?_⟩
  intro x hx n
  have hc : Continuous (ev n) :=
    (continuous_apply (A := fun _ : ℕ => I) n).comp
      (continuous_subtype_val (p := fun y => y ∈ S))
  have ho : IsOpen ((ev n) ⁻¹' ({x n} : Set I)) :=
    (isOpen_discrete _).preimage hc
  obtain ⟨y, hy, heq⟩ := hdense.exists_mem_open ho ⟨⟨x, hx⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨n, y, hy, heq⟩

end
end FRONTIER10C.BorelPartition
