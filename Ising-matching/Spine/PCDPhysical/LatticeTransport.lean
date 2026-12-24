import Spine.PCDPhysical.SetLaw
import Spine.PCDBondOrderedAttachment

/-! S03: explicit centered integer box and edge-label transport. -/
namespace IsingMatching.PC31Physical
open Set

def cube (R : ℕ) : Set Vertex :=
  {x | ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ)}

def boundary (R : ℕ) : Set Vertex :=
  {x | x ∈ cube R ∧ ∃ i, x i = -(R : ℤ) ∨ x i = (R : ℤ)}

def boxShift (R : ℕ) (x : BondVertex R) : Vertex :=
  fun i => (x i).val - (R : ℤ)

theorem PCD_BOX_SHIFT_INJECTIVE (R : ℕ) : Function.Injective (boxShift R) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrFun h i
  change ((x i).val : ℤ) - (R : ℤ) = ((y i).val : ℤ) - (R : ℤ) at he
  omega

theorem PCD_BOX_SHIFT_IN_CUBE (R : ℕ) (x : BondVertex R) :
    boxShift R x ∈ cube R := by
  intro i
  have hi := (x i).isLt
  change -(R : ℤ) ≤ ((x i).val : ℤ) - (R : ℤ) ∧
    ((x i).val : ℤ) - (R : ℤ) ≤ (R : ℤ)
  omega

def boxUnshift (R : ℕ) (x : {x : Vertex // x ∈ cube R}) : BondVertex R :=
  fun i => ⟨Int.toNat (x.val i + (R : ℤ)), by
    have hi := x.property i
    omega⟩

theorem PCD_BOX_SHIFT_UNSHIFT (R : ℕ) (x : {x : Vertex // x ∈ cube R}) :
    boxShift R (boxUnshift R x) = x.val := by
  funext i
  have hi := x.property i
  change (Int.toNat (x.val i + (R : ℤ)) : ℤ) - (R : ℤ) = x.val i
  omega

theorem PCD_BOX_UNSHIFT_SHIFT (R : ℕ) (x : BondVertex R) :
    boxUnshift R ⟨boxShift R x, PCD_BOX_SHIFT_IN_CUBE R x⟩ = x := by
  apply PCD_BOX_SHIFT_INJECTIVE R
  exact PCD_BOX_SHIFT_UNSHIFT R _

noncomputable def boxVertexEquiv (R : ℕ) :
    BondVertex R ≃ {x : Vertex // x ∈ cube R} where
  toFun x := ⟨boxShift R x, PCD_BOX_SHIFT_IN_CUBE R x⟩
  invFun := boxUnshift R
  left_inv := PCD_BOX_UNSHIFT_SHIFT R
  right_inv x := Subtype.ext (PCD_BOX_SHIFT_UNSHIFT R x)

theorem PCD_BOX_CENTER_SHIFT (R : ℕ) :
    boxShift R (IsingCriticality.boxCenter 3 R) = (0 : Vertex) := by
  funext i
  simp [boxShift, IsingCriticality.boxCenter]

theorem PCD_BOX_BOUNDARY_TRANSPORT (R : ℕ) (x : BondVertex R) :
    IsingCriticality.OnBoxBoundary 3 R x ↔ boxShift R x ∈ boundary R := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨PCD_BOX_SHIFT_IN_CUBE R x, i, ?_⟩
    rcases hi with h|h
    · left
      change ((x i).val : ℤ) - (R : ℤ) = -(R : ℤ)
      omega
    · right
      change ((x i).val : ℤ) - (R : ℤ) = (R : ℤ)
      omega
  · rintro ⟨_,i,hi⟩
    refine ⟨i, ?_⟩
    rcases hi with h|h
    · left
      change ((x i).val : ℤ) - (R : ℤ) = -(R : ℤ) at h
      omega
    · right
      change ((x i).val : ℤ) - (R : ℤ) = (R : ℤ) at h
      omega

theorem PCD_BOX_EDGE_CHANGED (R : ℕ) (e : ↥(bondEdges R)) :
    ∃ i : Fin 3, (e.val.2 i).val = (e.val.1 i).val + 1 ∧
      ∀ j : Fin 3, j ≠ i → e.val.2 j = e.val.1 j := by
  have h := e.property
  unfold bondEdges IsingCriticality.boxEdges at h
  exact (Finset.mem_filter.mp h).2

noncomputable def boxEdgeDirection (R : ℕ) (e : ↥(bondEdges R)) : Fin 3 :=
  Classical.choose (PCD_BOX_EDGE_CHANGED R e)

theorem PCD_BOX_EDGE_DIRECTION_SPEC (R : ℕ) (e : ↥(bondEdges R)) :
    (e.val.2 (boxEdgeDirection R e)).val =
      (e.val.1 (boxEdgeDirection R e)).val + 1 ∧
    ∀ j : Fin 3, j ≠ boxEdgeDirection R e → e.val.2 j = e.val.1 j :=
  Classical.choose_spec (PCD_BOX_EDGE_CHANGED R e)

theorem PCD_BOX_EDGE_STEP (R : ℕ) (e : ↥(bondEdges R)) :
    boxShift R e.val.2 = step (boxShift R e.val.1) (boxEdgeDirection R e) := by
  funext j
  by_cases hj : j = boxEdgeDirection R e
  · rw [hj]
    have he := (PCD_BOX_EDGE_DIRECTION_SPEC R e).1
    change ((e.val.2 (boxEdgeDirection R e)).val : ℤ) - (R : ℤ) =
      ((e.val.1 (boxEdgeDirection R e)).val : ℤ) - (R : ℤ) +
        (if boxEdgeDirection R e = boxEdgeDirection R e then 1 else 0)
    simp only [he, Nat.cast_add, Nat.cast_one, if_true]
    ring
  · have he := (PCD_BOX_EDGE_DIRECTION_SPEC R e).2 j hj
    simp [boxShift, step, Ne.symm hj, he]

noncomputable def boxBondEmbedding (R : ℕ) : ↥(bondEdges R) ↪ Bond where
  toFun e := (boxShift R e.val.1, boxEdgeDirection R e)
  inj' := by
    intro e f h
    have hx : boxShift R e.val.1 = boxShift R f.val.1 := congrArg Prod.fst h
    have hi : boxEdgeDirection R e = boxEdgeDirection R f := congrArg Prod.snd h
    apply Subtype.ext
    apply Prod.ext
    · exact PCD_BOX_SHIFT_INJECTIVE R hx
    · apply PCD_BOX_SHIFT_INJECTIVE R
      rw [PCD_BOX_EDGE_STEP R e, PCD_BOX_EDGE_STEP R f, hx, hi]

noncomputable def boxBondImage (R : ℕ) : Finset Bond :=
  (bondEdges R).attach.map (boxBondEmbedding R)

theorem PCD_BOX_BOND_IMAGE_CARD (R : ℕ) :
    (boxBondImage R).card = (bondEdges R).card := by
  simp [boxBondImage]

theorem PCD_BOX_BOND_IMAGE_INTERNAL (R : ℕ) (e : ↥(bondEdges R)) :
    (boxBondEmbedding R e).1 ∈ cube R ∧
      step (boxBondEmbedding R e).1 (boxBondEmbedding R e).2 ∈ cube R := by
  change boxShift R e.val.1 ∈ cube R ∧
    step (boxShift R e.val.1) (boxEdgeDirection R e) ∈ cube R
  rw [← PCD_BOX_EDGE_STEP R e]
  exact ⟨PCD_BOX_SHIFT_IN_CUBE R _, PCD_BOX_SHIFT_IN_CUBE R _⟩

/-- Paths used by the one-arm event stay in the specified cube. -/
def Within (R : ℕ) (ω : Configuration) (x y : Vertex) : Prop :=
  x ∈ cube R ∧ y ∈ cube R ∧ OpenAdj ω x y

def oneArm (R : ℕ) : Set Configuration :=
  {ω | ∃ x ∈ boundary R, Relation.ReflTransGen (Within R ω) (0 : Vertex) x}

theorem PC31_BOND_IMAGE_MEM (R : ℕ) (e : ↥(bondEdges R)) :
    boxBondEmbedding R e ∈ boxBondImage R := by
  classical
  unfold boxBondImage
  exact Finset.mem_map.mpr ⟨e, Finset.mem_attach _ _, rfl⟩

noncomputable def PC31_BOND_IMAGE_EQUIV (R : ℕ) :
    ↥(bondEdges R) ≃ ↥(boxBondImage R) :=
  Equiv.ofBijective
    (fun e => ⟨boxBondEmbedding R e, PC31_BOND_IMAGE_MEM R e⟩)
    (by
      constructor
      · intro a b h
        exact (boxBondEmbedding R).injective (congrArg Subtype.val h)
      · intro b
        classical
        have hb := b.property
        unfold boxBondImage at hb
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hb
        exact ⟨a, Subtype.ext ha⟩)

theorem PC31_STEP_DIRECTION_INJECTIVE (x : Vertex) :
    Function.Injective (step x) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [step, Ne.symm hij] at he

theorem PC31_INTERNAL_EDGE_MEM
    (R : ℕ) (x : Vertex) (i : Fin 3)
    (hx : x ∈ cube R) (hy : step x i ∈ cube R) :
    (boxUnshift R ⟨x,hx⟩,
      boxUnshift R ⟨step x i,hy⟩) ∈ bondEdges R := by
  classical
  unfold bondEdges IsingCriticality.boxEdges
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, ?_⟩
  · change (boxUnshift R ⟨step x i,hy⟩ i).val =
      (boxUnshift R ⟨x,hx⟩ i).val + 1
    have h₁ := congrFun (PCD_BOX_SHIFT_UNSHIFT R ⟨x,hx⟩) i
    have h₂ := congrFun (PCD_BOX_SHIFT_UNSHIFT R ⟨step x i,hy⟩) i
    change ((boxUnshift R ⟨x,hx⟩ i).val : ℤ) - (R : ℤ) = x i at h₁
    change ((boxUnshift R ⟨step x i,hy⟩ i).val : ℤ) - (R : ℤ) =
      step x i i at h₂
    simp only [step, if_true] at h₂
    omega
  · intro j hj
    apply Fin.ext
    change (boxUnshift R ⟨step x i,hy⟩ j).val =
      (boxUnshift R ⟨x,hx⟩ j).val
    have h₁ := congrFun (PCD_BOX_SHIFT_UNSHIFT R ⟨x,hx⟩) j
    have h₂ := congrFun (PCD_BOX_SHIFT_UNSHIFT R ⟨step x i,hy⟩) j
    change ((boxUnshift R ⟨x,hx⟩ j).val : ℤ) - (R : ℤ) = x j at h₁
    change ((boxUnshift R ⟨step x i,hy⟩ j).val : ℤ) - (R : ℤ) =
      step x i j at h₂
    simp only [step, if_neg (Ne.symm hj), add_zero] at h₂
    omega

theorem PC31_INTERNAL_BOND_COMPLETE
    (R : ℕ) (x : Vertex) (i : Fin 3)
    (hx : x ∈ cube R) (hy : step x i ∈ cube R) :
    (x,i) ∈ boxBondImage R := by
  let e : ↥(bondEdges R) :=
    ⟨(boxUnshift R ⟨x,hx⟩, boxUnshift R ⟨step x i,hy⟩),
      PC31_INTERNAL_EDGE_MEM R x i hx hy⟩
  have h₁ : boxShift R e.val.1 = x := PCD_BOX_SHIFT_UNSHIFT R ⟨x,hx⟩
  have h₂ : boxShift R e.val.2 = step x i :=
    PCD_BOX_SHIFT_UNSHIFT R ⟨step x i,hy⟩
  have hd : boxEdgeDirection R e = i := by
    apply PC31_STEP_DIRECTION_INJECTIVE x
    calc
      step x (boxEdgeDirection R e) =
          step (boxShift R e.val.1) (boxEdgeDirection R e) :=
        congrArg (fun z => step z (boxEdgeDirection R e)) h₁.symm
      _ = boxShift R e.val.2 := (PCD_BOX_EDGE_STEP R e).symm
      _ = step x i := h₂
  have he : boxBondEmbedding R e = (x,i) := Prod.ext h₁ hd
  rw [← he]
  exact PC31_BOND_IMAGE_MEM R e

end IsingMatching.PC31Physical
