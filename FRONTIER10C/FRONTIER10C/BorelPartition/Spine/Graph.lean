import FRONTIER10C.BorelPartition.Spine.Statements

/-! Closed graph representation with Borel witness coordinates. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/- A unique closed witness for each element of a Borel set.
The measurable structure on the sequence space is fixed explicitly below. -/
namespace BorelGraph

open Set

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def Code (A : Set X) : Prop :=
  ∃ w : X → (ℕ → ℕ),
    IsClosed {p : X × (ℕ → ℕ) | p.1 ∈ A ∧ p.2 = w p.1} ∧
    ∀ n k : ℕ, MeasurableSet {x : X | w x n = k}

theorem of_closed {A : Set X} (h : IsClosed A) : Code A := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · have hc : IsClosed ({fun _ : ℕ => (0 : ℕ)} : Set (ℕ → ℕ)) :=
      isClosed_singleton
    exact (h.preimage continuous_fst).inter (hc.preimage continuous_snd)
  · intro n k
    by_cases h : 0 = k <;> simp [h]

theorem inter_nat (A : ℕ → Set X) (h : ∀ i, Code (A i)) :
    Code (⋂ i, A i) := by
  classical
  unfold Code at h
  choose w hw hm using h
  let f : X → (ℕ → ℕ) :=
    fun x k => w (Nat.unpair k).1 x (Nat.unpair k).2
  let r : ℕ → X × (ℕ → ℕ) → X × (ℕ → ℕ) :=
    fun i p => (p.1, fun j => p.2 (Nat.pair i j))
  have hr (i : ℕ) : Continuous (r i) := by
    exact continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply (A := fun _ : ℕ => ℕ) (Nat.pair i j)).comp continuous_snd)
  refine ⟨f, ?_, fun n k => hm (Nat.unpair n).1 (Nat.unpair n).2 k⟩
  have eq :
      {p : X × (ℕ → ℕ) | p.1 ∈ (⋂ i, A i) ∧ p.2 = f p.1} =
      ⋂ i, (r i) ⁻¹' {p | p.1 ∈ A i ∧ p.2 = w i p.1} := by
    apply Set.ext
    intro p
    rw [Set.mem_iInter]
    change (p.1 ∈ (⋂ i, A i) ∧ p.2 = f p.1) ↔
      ∀ i, p.1 ∈ A i ∧ (fun j => p.2 (Nat.pair i j)) = w i p.1
    constructor
    · rintro ⟨hA, he⟩ i
      refine ⟨Set.mem_iInter.mp hA i, ?_⟩
      funext j
      rw [he]
      simp only [f, Nat.unpair_pair]
    · intro hi
      refine ⟨Set.mem_iInter.mpr fun i => (hi i).1, ?_⟩
      funext k
      have hk := congrFun (hi (Nat.unpair k).1).2 (Nat.unpair k).2
      simpa only [f, Nat.pair_unpair] using hk
  rw [eq]
  exact isClosed_iInter fun i => (hw i).preimage (hr i)

theorem disjoint_union (A : ℕ → Set X)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (ha : ∀ i, MeasurableSet (A i)) (h : ∀ i, Code (A i)) :
    Code (⋃ i, A i) := by
  classical
  unfold Code at h
  choose w hw hm using h
  let g : X → ℕ := fun x =>
    if h : ∃ i, x ∈ A i then Classical.choose h else 0
  have hg (x : X) (i : ℕ) (hx : x ∈ A i) : g x = i := by
    have hex : ∃ j, x ∈ A j := ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hex]
    by_contra hne
    exact Set.disjoint_left.mp (hd _ _ hne) (Classical.choose_spec hex) hx
  have hg0 (x : X) (hx : x ∉ ⋃ i, A i) : g x = 0 := by
    have hn : ¬∃ i, x ∈ A i := fun h => hx (Set.mem_iUnion.mpr h)
    simp only [g, dif_neg hn]
  have hsel (R : ℕ → X → Prop) (hR : ∀ i, MeasurableSet {x | R i x}) :
      MeasurableSet {x | R (g x) x} := by
    have eq : {x | R (g x) x} =
        ((⋃ i, A i)ᶜ ∩ {x | R 0 x}) ∪ ⋃ i, A i ∩ {x | R i x} := by
      ext x
      constructor
      · intro hx
        change R (g x) x at hx
        by_cases hb : x ∈ ⋃ i, A i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
          rw [hg x i hi] at hx
          exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hx⟩)
        · rw [hg0 x hb] at hx
          exact Or.inl ⟨hb, hx⟩
      · rintro (⟨hb, hx⟩ | hu)
        · change R (g x) x
          rw [hg0 x hb]
          exact hx
        · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion.mp hu
          change R (g x) x
          rw [hg x i hi]
          exact hx
    rw [eq]
    exact ((MeasurableSet.iUnion ha).compl.inter (hR 0)).union
      (MeasurableSet.iUnion fun i => (ha i).inter (hR i))
  let f : X → (ℕ → ℕ) := fun x k =>
    Nat.casesOn (motive := fun _ => ℕ) k (g x) (w (g x) x)
  let r : X × (ℕ → ℕ) → X × (ℕ → ℕ) :=
    fun p => (p.1, fun j => p.2 (j + 1))
  have hr : Continuous r := by
    exact continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply (A := fun _ : ℕ => ℕ) (j + 1)).comp continuous_snd)
  refine ⟨f, ?_, ?_⟩
  · have eq :
        {p : X × (ℕ → ℕ) | p.1 ∈ (⋃ i, A i) ∧ p.2 = f p.1} =
        ⋂ i, ({p : X × (ℕ → ℕ) | p.2 0 ≠ i} ∪
          r ⁻¹' {p | p.1 ∈ A i ∧ p.2 = w i p.1}) := by
      apply Set.ext
      intro p
      rw [Set.mem_iInter]
      change (p.1 ∈ (⋃ i, A i) ∧ p.2 = f p.1) ↔
        ∀ i, p.2 0 ≠ i ∨ (p.1 ∈ A i ∧ (fun j => p.2 (j+1)) = w i p.1)
      constructor
      · rintro ⟨ha', he⟩ i
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha'
        by_cases h0 : p.2 0 = i
        · have hi : g p.1 = i := by rw [he] at h0; exact h0
          have hji := (hg _ j hj).symm.trans hi
          subst j
          refine Or.inr ⟨hj, ?_⟩
          funext k
          rw [he]
          change w (g p.1) p.1 k = w i p.1 k
          rw [hi]
        · exact Or.inl h0
      · intro h'
        obtain ⟨hi, ht⟩ := (h' (p.2 0)).resolve_left (fun h => h rfl)
        refine ⟨Set.mem_iUnion.mpr ⟨_, hi⟩, ?_⟩
        funext k
        cases k with
        | zero =>
          change p.2 0 = g p.1
          exact (hg _ _ hi).symm
        | succ k =>
          change p.2 (k+1) = w (g p.1) p.1 k
          rw [hg _ _ hi]
          exact congrFun ht k
    rw [eq]
    apply isClosed_iInter
    intro i
    have ho : IsOpen ({i} : Set ℕ) := isOpen_discrete _
    have head : Continuous (fun p : X × (ℕ → ℕ) => p.2 0) :=
      (continuous_apply (A := fun _ : ℕ => ℕ) 0).comp continuous_snd
    exact (ho.isClosed_compl.preimage head).union ((hw i).preimage hr)
  · intro n k
    cases n with
    | zero =>
      refine hsel (fun i _ => i = k) ?_
      intro i
      by_cases h : i = k <;> simp [h]
    | succ n => exact hsel (fun i x => w i x n = k) (fun i => hm i n k)

/- Clopen sets generate the Borel σ-algebra even for an uncountable
alphabet. Group the cylinders contained in an open set by their length. -/
theorem borel_eq_clopen {I : Type} [TopologicalSpace I] [DiscreteTopology I] :
    borel (ℕ → I) = MeasurableSpace.generateFrom
      {t : Set (ℕ → I) | IsOpen t ∧ IsClosed t} := by
  unfold borel
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    change IsOpen U at hU
    let V : ℕ → Set (ℕ → I) := fun n => {x | PiNat.cylinder x n ⊆ U}
    have hv (n : ℕ) : IsOpen (V n) ∧ IsClosed (V n) := by
      constructor
      · refine isOpen_iff_mem_nhds.mpr ?_
        intro x hx
        refine Filter.mem_of_superset
          ((PiNat.isOpen_cylinder (fun _ : ℕ => I) x n).mem_nhds
            (PiNat.self_mem_cylinder x n)) ?_
        intro y hy
        change PiNat.cylinder y n ⊆ U
        rw [PiNat.mem_cylinder_iff_eq.mp hy]
        exact hx
      · apply isOpen_compl_iff.mp
        refine isOpen_iff_mem_nhds.mpr ?_
        intro x hx
        refine Filter.mem_of_superset
          ((PiNat.isOpen_cylinder (fun _ : ℕ => I) x n).mem_nhds
            (PiNat.self_mem_cylinder x n)) ?_
        intro y hy
        change ¬ (PiNat.cylinder y n ⊆ U)
        rw [PiNat.mem_cylinder_iff_eq.mp hy]
        exact hx
    have hu : U = ⋃ n, V n := by
      ext x
      constructor
      · intro hx
        obtain ⟨v, ⟨y, n, rfl⟩, hy, hv'⟩ :=
          (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => I)).exists_subset_of_mem_open hx hU
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        change PiNat.cylinder x n ⊆ U
        rw [PiNat.mem_cylinder_iff_eq.mp hy]
        exact hv'
      · intro hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        change PiNat.cylinder x n ⊆ U at hn
        exact hn (PiNat.self_mem_cylinder x n)
    rw [hu]
    exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom (hv n)
  · apply MeasurableSpace.generateFrom_le
    intro U hU
    exact MeasurableSpace.measurableSet_generateFrom hU.1

theorem paired {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (E : Set (ℕ → I)) (hE : BorelSet E) :
    @Code (ℕ → I) inferInstance (borel (ℕ → I)) E ∧
    @Code (ℕ → I) inferInstance (borel (ℕ → I)) Eᶜ := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  change Code E ∧ Code Eᶜ
  change MeasurableSet E at hE
  refine MeasurableSpace.induction_on_inter (m := borel (ℕ → I))
    (C := fun t _ => Code t ∧ Code tᶜ)
    (borel_eq_clopen (I := I)) ?_ ?_ ?_ ?_ ?_ E hE
  · exact fun _ hs _ ht _ => ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  · exact ⟨of_closed isClosed_empty, of_closed isOpen_empty.isClosed_compl⟩
  · intro t ht
    exact ⟨of_closed ht.2, of_closed ht.1.isClosed_compl⟩
  · intro t _ ih
    exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  · intro f hd hm ih
    refine ⟨disjoint_union f (fun i j h => hd h) hm (fun i => (ih i).1), ?_⟩
    rw [Set.compl_iUnion]
    exact inter_nat (fun i => (f i)ᶜ) fun i => (ih i).2

end BorelGraph

theorem borel_graph {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    {E : Set (ℕ → I)} (hE : BorelSet E) :
    ∃ w : (ℕ → I) → (ℕ → ℕ),
      IsClosed {p : (ℕ → I) × (ℕ → ℕ) | p.1 ∈ E ∧ p.2 = w p.1} ∧
      ∀ n k : ℕ, BorelSet {x : ℕ → I | w x n = k} :=
  (BorelGraph.paired E hE).1

theorem borel_witness {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    {E : Set (ℕ → I)} (hE : BorelSet E) :
    ∃ F : Set ((ℕ → I) × (ℕ → ℕ)), IsClosed F ∧ Prod.fst '' F = E := by
  obtain ⟨w, hw, -⟩ := borel_graph hE
  refine ⟨_, hw, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    exact ⟨(x, w x), ⟨hx, rfl⟩, rfl⟩

end
end FRONTIER10C.BorelPartition
