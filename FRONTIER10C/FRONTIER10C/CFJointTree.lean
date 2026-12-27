import FRONTIER10C.CFDependence
import FRONTIER10C.CFTransport
import FRONTIER10C.CFTreeLimit

/-!
One evaluated orbit supplies a different coordinate for every finite
continued-fraction prefix. All the node values are jointly independent.
The full orbit of each individual node is separately independent.
-/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

/-- Assign a coordinate of the fixed starting orbit to each node. -/
def cfOrbitTree (t : Input) (z : ℝ) (ρ : CFNode → TestIndex) : CFNode → ℝ :=
  cfTree (orbitAt t z ∘ ρ)

/-- Joint independence holds exactly when no coordinate is reused. -/
theorem cfOrbitTree_independent_iff (t : Input) {z : ℝ} (hz : z ∈ Set.range (ev t))
    (hi : Irrational z) (ρ : CFNode → TestIndex) :
    AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (cfOrbitTree t z ρ) ↔
      Function.Injective ρ := by
  have hm (w : CFNode) (E : IntermediateField ℚ ℝ) :
      cfOrbitTree t z ρ w ∈ E ↔ (orbitAt t z ∘ ρ) w ∈ E :=
    cfNodeValue_mem w _ E
  constructor
  · intro h
    have hq : AlgebraicIndependent ℚ (cfOrbitTree t z ρ) :=
      h.restrictScalars (algebraMap ℚ (↥(algebraicClosure ℚ ℝ))).injective
    have hx : AlgebraicIndependent ℚ (orbitAt t z ∘ ρ) :=
      cf_transport hq (fun w E => (hm w E).symm)
    intro w v hwv
    exact hx.injective (congrArg (orbitAt t z) hwv)
  · intro hρ
    have hx := ((orbitAt_iff_irrational t hz).mpr hi).comp ρ hρ
    exact (cf_transport hx hm).algebraicClosure

/-- The transformation preserves the generated field for every subfamily. -/
theorem cfOrbitTree_subfield (t : Input) (z : ℝ) (ρ : CFNode → TestIndex) (s : Set CFNode) :
    IntermediateField.adjoin ℚ (cfOrbitTree t z ρ '' s) =
      IntermediateField.adjoin ℚ ((orbitAt t z ∘ ρ) '' s) :=
  cf_adjoin_eq (x := orbitAt t z ∘ ρ) (y := cfOrbitTree t z ρ)
    (fun w E => cfNodeValue_mem w _ E) s

theorem cfOrbitTree_field (t : Input) (z : ℝ) (e : CFNode ≃ TestIndex) :
    IntermediateField.adjoin ℚ (Set.range (cfOrbitTree t z e)) =
      IntermediateField.adjoin ℚ (Set.range (orbitAt t z)) := by
  have he : Set.range (orbitAt t z ∘ e) = Set.range (orbitAt t z) := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨e w, rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i, by simp⟩
  have h := cfOrbitTree_subfield t z e Set.univ
  rw [Set.image_univ, Set.image_univ, he] at h
  exact h

theorem cfOrbitTree_seed (t : Input) {z : ℝ} (hz : z ∈ Set.range (ev t))
    (hi : Irrational z) (i : TestIndex) :
    CFSeed t (Int.fract (orbitAt t z i)) := by
  have hir := (((orbitAt_iff_irrational t hz).mpr hi).transcendental i).irrational
  have hf : Irrational (Int.fract (orbitAt t z i)) := hir.sub_intCast ⌊orbitAt t z i⌋
  refine ⟨?_, ⟨lt_of_le_of_ne (Int.fract_nonneg _) hf.ne_zero.symm,
    Int.fract_lt_one _⟩, hf⟩
  obtain ⟨x, rfl⟩ := hz
  rw [orbitAt_ev]
  refine ⟨tests x i - (⌊ev t (tests x i)⌋ : K), ?_⟩
  rw [map_sub, map_intCast] <;> rfl

theorem cfOrbitTree_node (t : Input) {z : ℝ} (hz : z ∈ Set.range (ev t))
    (hi : Irrational z) (ρ : CFNode → TestIndex) (w : CFNode) :
    cfOrbitTree t z ρ w ∈ Set.range (ev t) ∧
    Transcendental ℚ (cfOrbitTree t z ρ w) ∧
    AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (orbitAt t (cfOrbitTree t z ρ w)) := by
  obtain ⟨⟨a,n⟩,hw⟩ := cfNode_surjective w
  change cfNode a n = w at hw
  subst w
  unfold cfOrbitTree
  rw [cfTree_stage]
  have hs := cfOrbitTree_seed t hz hi (ρ (cfNode a n))
  have h := cf_finite_transcendence t _ hs a n
  exact ⟨h.1, h.2, cf_finite_independence t _ hs a n⟩

/-- Properties of the entire tree and of each path through it. -/
def CFJointProperty (t : Input) (z : ℝ) (Y : CFNode → ℝ) : Prop :=
  AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) Y ∧
  DenseRange Y ∧
  IntermediateField.adjoin ℚ (Set.range Y) =
    IntermediateField.adjoin ℚ (Set.range (orbitAt t z)) ∧
  (∀ w, Y w ∈ Set.range (ev t) ∧ Transcendental ℚ (Y w) ∧
    AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (orbitAt t (Y w))) ∧
  (∀ a : CFCode,
    AlgebraicIndependent (↥(algebraicClosure ℚ ℝ)) (Y ∘ cfNode a) ∧
    Tendsto (fun n => Y (cfNode a n)) atTop (𝓝 (cfEquiv a).val) ∧
    ∀ n : ℕ, |Y (cfNode a n) - (cfEquiv a).val| ≤ 1 / (Nat.fib (n+1) : ℝ)^2) ∧
  ∀ y : ℝ, Irrational y ↔
    ∃! a : CFCode, Tendsto (fun n => Y (cfNode a n)) atTop (𝓝 y)

theorem cfOrbitTree_joint (e : CFNode ≃ TestIndex) (t : Input) {z : ℝ}
    (hz : z ∈ Set.range (ev t)) (hi : Irrational z) :
    CFJointProperty t z (cfOrbitTree t z e) := by
  have h := (cfOrbitTree_independent_iff t hz hi e).mpr e.injective
  let x : CFNode → ℝ := orbitAt t z ∘ e
  exact ⟨h, cfTree_dense x, cfOrbitTree_field t z e, cfOrbitTree_node t hz hi e,
    fun a => ⟨h.comp (cfNode a) (cfNode_injective a), cfTree_tendsto x a, cfTree_error x a⟩,
    cfTree_exact x⟩

/-- One enumeration works for every input and every irrational element
in its evaluation field, including the seeds constructed for T01–T05. -/
theorem JOINT_TRANSCENDENTAL_IRRATIONAL_GENERATION :
    ∃ e : CFNode ≃ TestIndex, ∀ t : Input,
      (∃ z : ℝ, CFSeed t z) ∧
      ∀ z ∈ Set.range (ev t), Irrational z → CFJointProperty t z (cfOrbitTree t z e) := by
  letI : Nonempty Factor := ⟨⟨1, le_rfl⟩⟩
  obtain ⟨e⟩ := (inferInstance : Nonempty (CFNode ≃ TestIndex))
  exact ⟨e, fun t => ⟨cf_seed_exists t, fun _ hz hi => cfOrbitTree_joint e t hz hi⟩⟩

end
end FRONTIER10C.DTA
