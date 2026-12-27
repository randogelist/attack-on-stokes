import MMSMPhysical.EmporerLink.Spine.Tight
import MMSMPhysical.Spine.Emporer
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! A single sequence of continuous linear probes for an entire native case.
The law, viscosity, flow and graph do not enter the selection. -/
noncomputable section
open BTierLeanTreeMirror Set TopologicalSpace Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink
variable {i : MMSM.Case}

structure Probes (i : MMSM.Case) where
  row : ℕ → Data i →L[ℝ] ℝ
  separates : ∀ a b, a ≠ b → ∃ k, 2 < (row k a - row k b) ^ 2

namespace Probes

/-- Countable extraction also works for an uncountable starting dictionary.
A dummy zero row handles an empty index type. -/
theorem thin {J : Type} (p : J → Data i →L[ℝ] ℝ)
    (hp : ∀ a b, a ≠ b → ∃ j, p j a ≠ p j b) :
    ∃ B : Probes i, ∀ k, B.row k = 0 ∨ ∃ (j : J) (r : ℝ), B.row k = r • p j := by
  letI : SecondCountableTopology (Data i) := CXCore.dataSecond i
  let q : Option (J × ℝ) → Data i →L[ℝ] ℝ
    | none => 0
    | some (j,r) => r • p j
  let D : Set (Data i × Data i) := {z | z.1 ≠ z.2}
  let U := fun t => {z : Data i × Data i | 2 < (q t z.1 - q t z.2) ^ 2}
  have ho : ∀ t, IsOpen (U t) := by
    intro t
    have cont : Continuous (fun z : Data i × Data i => (q t z.1 - q t z.2) ^ 2) := by
      fun_prop
    exact isOpen_lt continuous_const cont
  have hc : D ⊆ ⋃ t, U t := by
    rintro ⟨a,b⟩ h
    obtain ⟨j,hj⟩ := hp a b h
    let r : ℝ := 2 / (p j a - p j b)
    have he : r * p j a - r * p j b = 2 := by
      rw [← mul_sub]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
    refine Set.mem_iUnion.mpr ⟨some (j,r), ?_⟩
    change 2 < (r * p j a - r * p j b) ^ 2
    rw [he]
    norm_num
  obtain ⟨seq,hseq⟩ :=
    (HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover U ho hc
  have hs : ∀ a b, a ≠ b → ∃ k, 2 < (q (seq k) a - q (seq k) b) ^ 2 := by
    intro a b h
    exact Set.mem_iUnion.mp (hseq (show (a,b) ∈ D from h))
  refine ⟨⟨fun k => q (seq k),hs⟩, ?_⟩
  intro k
  change q (seq k) = 0 ∨ ∃ (j : J) (r : ℝ), q (seq k) = r • p j
  cases seq k with
  | none => exact Or.inl rfl
  | some t => exact Or.inr ⟨t.1, t.2, by cases t; rfl⟩

def universal (i : MMSM.Case) : Probes i :=
  Classical.choose (thin (i := i) (fun f : Data i →L[ℝ] ℝ => f)
    (fun _ _ h => native_separates h))

variable (B : Probes i)

def observe (N : ℕ) : Data i →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin N => B.row j.val

/-- A common prefix separates all pairs, including for every larger width. -/
theorem separate_compacts {C F : Set (Data i)} (hC : IsCompact C) (hF : IsCompact F)
    (hdis : ∀ a ∈ F, ∀ b ∈ C, a ≠ b) :
    ∀ᶠ N in atTop, ∀ a ∈ F, ∀ b ∈ C,
      2 < squaredDistance (B.observe N a) (B.observe N b) := by
  let U (N : ℕ) : Set (Data i × Data i) :=
    ⋃ k : ℕ, ⋃ _ : k < N, {z | 2 < (B.row k z.1 - B.row k z.2) ^ 2}
  have ho (N : ℕ) : IsOpen (U N) := by
    refine isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
    have cont : Continuous (fun z : Data i × Data i =>
        (B.row k z.1 - B.row k z.2) ^ 2) := by fun_prop
    exact isOpen_lt continuous_const cont
  have hc : F ×ˢ C ⊆ ⋃ N, U N := by
    rintro ⟨a,b⟩ h
    obtain ⟨k,hk⟩ := B.separates a b (hdis a h.1 b h.2)
    exact Set.mem_iUnion.mpr ⟨k+1, Set.mem_iUnion.mpr ⟨k,
      Set.mem_iUnion.mpr ⟨Nat.lt_succ_self k,hk⟩⟩⟩
  have hm : Monotone U := by
    intro N M h z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hkN, hsep⟩ := Set.mem_iUnion.mp hk
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkN.trans_le h, hsep⟩⟩
  obtain ⟨m, hm0⟩ := (hF.prod hC).elim_directed_cover U ho hc hm.directed_le
  filter_upwards [eventually_ge_atTop m] with N hN
  intro a ha b hb
  have hz : (a,b) ∈ U N := hm hN (hm0 ⟨ha,hb⟩)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hkN,hsep⟩ := Set.mem_iUnion.mp hk
  let j : Fin N := ⟨k,hkN⟩
  have hs : 2 < (B.observe N a j - B.observe N b j) ^ 2 := hsep
  exact hs.trans_le (Finset.single_le_sum
    (f := fun t => (B.observe N a t - B.observe N b t) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- The selected centers remain genuine elements of C. -/
theorem centers (N : ℕ) {C : Set (Data i)} (hC : IsCompact C) :
    ∃ m : ℕ, ∃ c : Fin m → C, ∀ a ∈ C, ∃ j,
      squaredDistance (B.observe N a) (B.observe N (c j).val) < 1 := by
  classical
  let U (b : C) : Set (Data i) :=
    {a | squaredDistance (B.observe N a) (B.observe N b.val) < 1}
  have ho : ∀ b, IsOpen (U b) := by
    intro b
    have hc : Continuous (fun a => squaredDistance (B.observe N a) (B.observe N b.val)) := by
      unfold squaredDistance
      fun_prop
    exact isOpen_lt hc continuous_const
  have hcov : C ⊆ ⋃ b, U b := by
    intro a ha
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    change squaredDistance (B.observe N a) (B.observe N a) < 1
    simp [squaredDistance]
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U ho hcov
  refine ⟨s.card, fun j => (s.equivFin.symm j).val, ?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hs ha)
  obtain ⟨hbs,hmem⟩ := Set.mem_iUnion.mp hb
  refine ⟨s.equivFin ⟨b,hbs⟩, ?_⟩
  change a ∈ U (s.equivFin.symm (s.equivFin ⟨b,hbs⟩)).val
  rw [s.equivFin.symm_apply_apply]
  exact hmem

end Probes
end MMSMPhysical.EmporerLink
end
