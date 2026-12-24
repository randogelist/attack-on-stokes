import Spine.PCDPhysical.RestrictionLaw
import Spine.PCDPhysical.LatticeTransport

/-! S04: exact finite event sum and the two explicit coordinate-transport
obligations. The probability sum itself is no longer an open input. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable def connectedPatterns (R : ℕ) : Finset (Finset (BondVertex R × BondVertex R)) := by
  classical
  exact (bondEdges R).powerset.filter (boundaryConnected R)

noncomputable def localConnectedEvent (R : ℕ) : Set (Set (BondVertex R × BondVertex R)) :=
  ⋃ A ∈ connectedPatterns R, {(A : Set (BondVertex R × BondVertex R))}

theorem PCD_LOCAL_CONNECTED_EVENT_MEASURABLE (R : ℕ) :
    MeasurableSet (localConnectedEvent R) := by
  classical
  unfold localConnectedEvent
  apply MeasurableSet.iUnion
  intro A
  apply MeasurableSet.iUnion
  intro hA
  exact measurableSet_singleton _

theorem PCD_LOCAL_BOUNDARY_MASS (R : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (setBernoulli (bondEdges R : Set (BondVertex R × BondVertex R)) p).real
      (localConnectedEvent R) = bondW R (p : ℝ) := by
  classical
  unfold localConnectedEvent
  rw [PCD_FINITE_SET_EVENT_SUM p (bondEdges R) (connectedPatterns R)]
  · unfold connectedPatterns bondW
    rw [Finset.sum_filter]
  · intro A hA
    exact Finset.mem_powerset.mp ((Finset.mem_filter.mp (show A ∈
      (bondEdges R).powerset.filter (boundaryConnected R) from hA)).1)

noncomputable def localRestriction (R : ℕ) (ω : Configuration) :
    Set (BondVertex R × BondVertex R) :=
  {e | ∃ h : e ∈ bondEdges R, boxBondEmbedding R ⟨e,h⟩ ∈ ω}

theorem PCD_LOCAL_RESTRICTION_MEASURABLE (R : ℕ) :
    Measurable (localRestriction R) := by
  classical
  let F : Configuration → (BondVertex R × BondVertex R → Prop) :=
    fun ω e => ∃ h : e ∈ bondEdges R, boxBondEmbedding R ⟨e,h⟩ ∈ ω
  have hf : Measurable F := by
    apply measurable_pi_lambda
    intro e
    by_cases he : e ∈ bondEdges R
    · have hh : (fun ω => F ω e) =
          fun ω => boxBondEmbedding R ⟨e,he⟩ ∈ ω := by
        funext ω
        apply propext
        simp [F, he]
      rw [hh]
      exact (measurable_pi_apply (boxBondEmbedding R ⟨e,he⟩)).comp
        MeasurableEquiv.setOfPred.symm.measurable
    · have hh : (fun ω => F ω e) = (fun _ : Configuration => False) := by
        funext ω
        apply propext
        simp [F, he]
      rw [hh]
      exact measurable_const
  exact MeasurableEquiv.setOfPred.measurable.comp hf

/-- Exact finite open-edge-set restriction is the remaining transport task:
pushforward onto the actual finite edge set, including absence outside it. -/
def LocalRestrictionLaw (R : ℕ) (p : Set.Icc (0 : ℝ) 1) : Prop :=
  (bondLaw p).map (localRestriction R) =
    setBernoulli (bondEdges R : Set (BondVertex R × BondVertex R)) p

/-- This is pointwise graph/path correspondence, rather than a statement
about masses. The finite event is defined independently from oneArm. -/
def LocalEventTransport (R : ℕ) : Prop :=
  oneArm R = localRestriction R ⁻¹' localConnectedEvent R

theorem PCD_BOUNDARY_CYLINDER_SUM (R : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (hm : Measurable (localRestriction R))
    (hlaw : LocalRestrictionLaw R p) (hgraph : LocalEventTransport R) :
    (bondLaw p).real (oneArm R) = bondW R (p : ℝ) := by
  calc
    _ = (bondLaw p).real (localRestriction R ⁻¹' localConnectedEvent R) := by
      rw [hgraph]
    _ = ((bondLaw p).map (localRestriction R)).real (localConnectedEvent R) :=
      (map_measureReal_apply hm (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE R)).symm
    _ = _ := by
      rw [hlaw]
      exact PCD_LOCAL_BOUNDARY_MASS R p

/-- Relabel the finite physical marginal as a set of local edge labels. -/
noncomputable def PC31_relabelImage (R : ℕ)
    (A : Set ↥(boxBondImage R)) : Set (BondVertex R × BondVertex R) :=
  {e | ∃ h : e ∈ bondEdges R, PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A}

theorem PC31_RESTRICTION_FACTOR (R : ℕ) :
    localRestriction R =
      PC31_relabelImage R ∘ restrictSet (boxBondImage R) := by
  funext ω
  ext e
  rfl

theorem PC31_RELABEL_IMAGE_MEASURABLE (R : ℕ) :
    Measurable (PC31_relabelImage R) := by
  classical
  let F : Set ↥(boxBondImage R) → (BondVertex R × BondVertex R → Prop) :=
    fun A e => ∃ h : e ∈ bondEdges R, PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A
  have hf : Measurable F := by
    apply measurable_pi_lambda
    intro e
    by_cases he : e ∈ bondEdges R
    · have hh : (fun A => F A e) =
          fun A => PC31_BOND_IMAGE_EQUIV R ⟨e,he⟩ ∈ A := by
        funext A
        apply propext
        simp [F, he]
      rw [hh]
      exact (measurable_pi_apply (PC31_BOND_IMAGE_EQUIV R ⟨e,he⟩)).comp
        MeasurableEquiv.setOfPred.symm.measurable
    · have hh : (fun A => F A e) = (fun _ : Set ↥(boxBondImage R) => False) := by
        funext A
        apply propext
        simp [F, he]
      rw [hh]
      exact measurable_const
  exact MeasurableEquiv.setOfPred.measurable.comp hf

theorem PC31_RELABEL_SUBSET (R : ℕ)
    (A : Set ↥(boxBondImage R)) :
    PC31_relabelImage R A ⊆
      (bondEdges R : Set (BondVertex R × BondVertex R)) := by
  intro e he
  change (∃ h : e ∈ bondEdges R,
    PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A) at he
  exact he.choose

theorem PC31_RELABEL_MEM (R : ℕ)
    (A : Set ↥(boxBondImage R)) (e : ↥(bondEdges R)) :
    e.val ∈ PC31_relabelImage R A ↔
      PC31_BOND_IMAGE_EQUIV R e ∈ A := by
  rcases e with ⟨e,he⟩
  change (∃ h : e ∈ bondEdges R,
    PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A) ↔ _
  constructor
  · rintro ⟨h,hh⟩
    exact hh
  · intro h
    exact ⟨he,h⟩

theorem PC31_RELABEL_INJECTIVE (R : ℕ) :
    Function.Injective (PC31_relabelImage R) := by
  intro A B h
  ext x
  obtain ⟨e,rfl⟩ := (PC31_BOND_IMAGE_EQUIV R).surjective x
  rw [← PC31_RELABEL_MEM R A e, ← PC31_RELABEL_MEM R B e, h]

theorem PC31_RELABEL_ATOM_PREIMAGE (R : ℕ)
    (A : Set ↥(boxBondImage R)) :
    PC31_relabelImage R ⁻¹' {PC31_relabelImage R A} = {A} := by
  apply Set.ext
  intro B
  change PC31_relabelImage R B = PC31_relabelImage R A ↔ B = A
  constructor
  · intro h
    exact PC31_RELABEL_INJECTIVE R h
  · intro h
    exact congrArg (PC31_relabelImage R) h

theorem PC31_RELABEL_ATOM_MAP (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) (A : Set ↥(boxBondImage R)) :
    ((setBernoulli (Set.univ : Set ↥(boxBondImage R)) p).map
      (PC31_relabelImage R)) {PC31_relabelImage R A} =
    setBernoulli (Set.univ : Set ↥(boxBondImage R)) p {A} := by
  rw [Measure.map_apply (PC31_RELABEL_IMAGE_MEASURABLE R)
    (measurableSet_singleton _), PC31_RELABEL_ATOM_PREIMAGE]

/-- Finite configurations relabel by the inverse coordinate equivalence
followed by the subtype embedding into local edge labels. -/
noncomputable def PC31_relabelFinset (R : ℕ)
    (A : Finset ↥(boxBondImage R)) :
    Finset (BondVertex R × BondVertex R) :=
  (A.map (PC31_BOND_IMAGE_EQUIV R).symm.toEmbedding).map
    (Function.Embedding.subtype (fun e => e ∈ bondEdges R))

theorem PC31_RELABEL_CARD (R : ℕ)
    (A : Finset ↥(boxBondImage R)) :
    (PC31_relabelFinset R A).card = A.card := by
  simp [PC31_relabelFinset]

theorem PC31_RELABEL_FINSET_COE (R : ℕ)
    (A : Finset ↥(boxBondImage R)) :
    (PC31_relabelFinset R A : Set (BondVertex R × BondVertex R)) =
      PC31_relabelImage R (A : Set ↥(boxBondImage R)) := by
  classical
  ext e
  constructor
  · intro he
    change e ∈ PC31_relabelFinset R A at he
    unfold PC31_relabelFinset at he
    obtain ⟨b,hb,hbe⟩ := Finset.mem_map.mp he
    obtain ⟨a,ha,hab⟩ := Finset.mem_map.mp hb
    change b.val = e at hbe
    subst e
    apply (PC31_RELABEL_MEM R _ b).2
    change (PC31_BOND_IMAGE_EQUIV R b) ∈ A
    change (PC31_BOND_IMAGE_EQUIV R).symm a = b at hab
    rw [← hab, Equiv.apply_symm_apply]
    exact ha
  · intro he
    obtain ⟨h,ha⟩ := (show ∃ h : e ∈ bondEdges R,
      PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ (A : Set ↥(boxBondImage R)) from he)
    change e ∈ PC31_relabelFinset R A
    unfold PC31_relabelFinset
    apply Finset.mem_map.mpr
    refine ⟨⟨e,h⟩, ?_, rfl⟩
    apply Finset.mem_map.mpr
    exact ⟨PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩, ha,
      (PC31_BOND_IMAGE_EQUIV R).symm_apply_apply _⟩

theorem PC31_RELABEL_ATOM_MASS (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) (A : Finset ↥(boxBondImage R)) :
    (setBernoulli (Set.univ : Set ↥(boxBondImage R)) p).real
      {(A : Set ↥(boxBondImage R))} =
    (setBernoulli (bondEdges R : Set (BondVertex R × BondVertex R)) p).real
      {PC31_relabelImage R (A : Set ↥(boxBondImage R))} := by
  classical
  have hs : PC31_relabelFinset R A ⊆ bondEdges R := by
    intro e he
    apply PC31_RELABEL_SUBSET R (A : Set ↥(boxBondImage R))
    rw [← PC31_RELABEL_FINSET_COE]
    exact he
  rw [← PC31_RELABEL_FINSET_COE,
    PCD_FINITE_SET_BERNOULLI_WEIGHT p (bondEdges R) (PC31_relabelFinset R A) hs,
    PC31_RELABEL_CARD]
  have hu : ((Finset.univ : Finset ↥(boxBondImage R)) :
      Set ↥(boxBondImage R)) = Set.univ := by simp
  rw [← hu, PCD_FINITE_SET_BERNOULLI_WEIGHT p Finset.univ A
    (Finset.subset_univ A)]
  simp [PCD_BOX_BOND_IMAGE_CARD]

theorem PC31_RELABEL_RANGE (R : ℕ)
    (B : Set (BondVertex R × BondVertex R))
    (hB : B ⊆ (bondEdges R : Set (BondVertex R × BondVertex R))) :
    ∃ A : Set ↥(boxBondImage R), PC31_relabelImage R A = B := by
  let A : Set ↥(boxBondImage R) :=
    {x | ((PC31_BOND_IMAGE_EQUIV R).symm x).val ∈ B}
  refine ⟨A, ?_⟩
  ext e
  constructor
  · intro he
    change (∃ h : e ∈ bondEdges R,
      PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A) at he
    obtain ⟨h,ha⟩ := he
    simpa [A] using ha
  · intro he
    change ∃ h : e ∈ bondEdges R,
      PC31_BOND_IMAGE_EQUIV R ⟨e,h⟩ ∈ A
    refine ⟨hB he, ?_⟩
    simpa [A] using he

theorem PC31_RELABEL_AE_SUPPORT (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ B ∂((setBernoulli (Set.univ : Set ↥(boxBondImage R)) p).map
      (PC31_relabelImage R)),
      B ⊆ (bondEdges R : Set (BondVertex R × BondVertex R)) := by
  rw [ae_map_iff (PC31_RELABEL_IMAGE_MEASURABLE R).aemeasurable]
  · exact Filter.Eventually.of_forall (PC31_RELABEL_SUBSET R)
  · classical
    exact (Set.to_countable _).measurableSet

theorem PC31_LOCAL_AE_SUPPORT (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ B ∂setBernoulli
      (bondEdges R : Set (BondVertex R × BondVertex R)) p,
      B ⊆ (bondEdges R : Set (BondVertex R × BondVertex R)) :=
  setBernoulli_ae_subset

theorem PC31_RELABEL_SINGLETON_EQ (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) (B : Set (BondVertex R × BondVertex R)) :
    ((setBernoulli (Set.univ : Set ↥(boxBondImage R)) p).map
      (PC31_relabelImage R)) {B} =
    setBernoulli (bondEdges R : Set (BondVertex R × BondVertex R)) p {B} := by
  classical
  by_cases hB : B ⊆ (bondEdges R : Set (BondVertex R × BondVertex R))
  · obtain ⟨A, rfl⟩ := PC31_RELABEL_RANGE R B hB
    rw [PC31_RELABEL_ATOM_MAP]
    let T : Finset ↥(boxBondImage R) := A.toFinset
    have hT : (T : Set ↥(boxBondImage R)) = A := by simp [T]
    have h := PC31_RELABEL_ATOM_MASS R p T
    rw [hT] at h
    unfold Measure.real at h
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  · have he : PC31_relabelImage R ⁻¹' {B} = ∅ := by
      apply Set.ext
      intro A
      change PC31_relabelImage R A = B ↔ False
      constructor
      · intro h
        apply hB
        rw [← h]
        exact PC31_RELABEL_SUBSET R A
      · exact False.elim
    rw [Measure.map_apply (PC31_RELABEL_IMAGE_MEASURABLE R)
      (measurableSet_singleton _), he, measure_empty]
    symm
    apply Measure.mono_null _ (PC31_LOCAL_AE_SUPPORT R p)
    intro C hC
    change C = B at hC
    subst C
    exact hB

theorem PC31_BERNOULLI_RELABEL (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) :
    (setBernoulli (Set.univ : Set ↥(boxBondImage R)) p).map
      (PC31_relabelImage R) =
    setBernoulli (bondEdges R : Set (BondVertex R × BondVertex R)) p := by
  classical
  apply Measure.ext_of_singleton
  intro B
  exact PC31_RELABEL_SINGLETON_EQ R p B

theorem PC31_LOCAL_RESTRICTION (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1) : LocalRestrictionLaw R p := by
  unfold LocalRestrictionLaw
  rw [PC31_RESTRICTION_FACTOR, ← Measure.map_map
    (PC31_RELABEL_IMAGE_MEASURABLE R)
    (PCD_SET_RESTRICTION_MEASURABLE (boxBondImage R))]
  unfold bondLaw
  rw [PCD_SET_BERNOULLI_RESTRICT]
  exact PC31_BERNOULLI_RELABEL R p

theorem PC31_LOCAL_EVENT_MEM (R : ℕ)
    (B : Set (BondVertex R × BondVertex R)) :
    B ∈ localConnectedEvent R ↔
      ∃ A : Finset (BondVertex R × BondVertex R),
        A ⊆ bondEdges R ∧ boundaryConnected R A ∧
          (A : Set (BondVertex R × BondVertex R)) = B := by
  classical
  constructor
  · intro h
    unfold localConnectedEvent at h
    obtain ⟨A,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hA,h⟩ := Set.mem_iUnion.mp h
    have hh := Finset.mem_filter.mp (show A ∈ connectedPatterns R from hA)
    exact ⟨A, Finset.mem_powerset.mp hh.1, hh.2,
      (Set.mem_singleton_iff.mp h).symm⟩
  · rintro ⟨A,hs,hc,h⟩
    unfold localConnectedEvent
    apply Set.mem_iUnion.mpr
    refine ⟨A, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hc⟩
    · exact Set.mem_singleton_iff.mpr h.symm

theorem PC31_ORIENTED_OPEN_TRANSPORT (R : ℕ)
    (ω : Configuration) (x y : BondVertex R)
    (h : (x,y) ∈ localRestriction R ω) :
    OpenAdj ω (boxShift R x) (boxShift R y) := by
  change ∃ he : (x,y) ∈ bondEdges R,
    boxBondEmbedding R ⟨(x,y),he⟩ ∈ ω at h
  obtain ⟨he,ho⟩ := h
  let e : ↥(bondEdges R) := ⟨(x,y),he⟩
  left
  exact ⟨boxEdgeDirection R e, PCD_BOX_EDGE_STEP R e, ho⟩

theorem PC31_OPEN_ADJ_SYMM (ω : Configuration) (x y : Vertex) :
    OpenAdj ω x y → OpenAdj ω y x := by
  intro h
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem PC31_OPEN_ADJ_FORWARD (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω)
    (x y : BondVertex R) (h : (openGraph R A).Adj x y) :
    OpenAdj ω (boxShift R x) (boxShift R y) := by
  change x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A) at h
  rcases h.2 with hxy | hyx
  · apply PC31_ORIENTED_OPEN_TRANSPORT R ω x y
    rw [← hA]
    exact hxy
  · apply PC31_OPEN_ADJ_SYMM
    apply PC31_ORIENTED_OPEN_TRANSPORT R ω y x
    rw [← hA]
    exact hyx

theorem PC31_ORIENTED_OPEN_REVERSE (R : ℕ)
    (ω : Configuration) (x y : BondVertex R) (i : Fin 3)
    (hy : boxShift R y = step (boxShift R x) i)
    (ho : (boxShift R x,i) ∈ ω) :
    (x,y) ∈ localRestriction R ω := by
  have hc' : step (boxShift R x) i ∈ cube R := by
    rw [← hy]
    exact PCD_BOX_SHIFT_IN_CUBE R y
  have hc := PC31_INTERNAL_BOND_COMPLETE R (boxShift R x) i
    (PCD_BOX_SHIFT_IN_CUBE R x) hc'
  unfold boxBondImage at hc
  obtain ⟨e, _, he⟩ := Finset.mem_map.mp hc
  have h₁ : boxShift R e.val.1 = boxShift R x := congrArg Prod.fst he
  have hi : boxEdgeDirection R e = i := congrArg Prod.snd he
  have h₂ : boxShift R e.val.2 = boxShift R y := by
    rw [PCD_BOX_EDGE_STEP R e, h₁, hi, ← hy]
  have hp : e.val = (x,y) := Prod.ext
    (PCD_BOX_SHIFT_INJECTIVE R h₁) (PCD_BOX_SHIFT_INJECTIVE R h₂)
  have hm : (x,y) ∈ bondEdges R := hp ▸ e.property
  refine ⟨hm, ?_⟩
  have hs : (⟨(x,y),hm⟩ : ↥(bondEdges R)) = e := Subtype.ext hp.symm
  rw [hs, he]
  exact ho

theorem PC31_STEP_NE (x : Vertex) (i : Fin 3) :
    step x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [step] at hi

theorem PC31_OPEN_ADJ_EQ (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω)
    (x y : BondVertex R) :
    (openGraph R A).Adj x y ↔
      OpenAdj ω (boxShift R x) (boxShift R y) := by
  constructor
  · exact PC31_OPEN_ADJ_FORWARD R ω A hA x y
  · intro h
    change x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A)
    rcases h with ⟨i,hi,ho⟩ | ⟨i,hi,ho⟩
    · refine ⟨?_, Or.inl ?_⟩
      · intro he
        subst y
        exact PC31_STEP_NE _ i hi.symm
      · have hm := PC31_ORIENTED_OPEN_REVERSE R ω x y i hi ho
        rw [← hA] at hm
        exact hm
    · refine ⟨?_, Or.inr ?_⟩
      · intro he
        subst y
        exact PC31_STEP_NE _ i hi.symm
      · have hm := PC31_ORIENTED_OPEN_REVERSE R ω y x i hi ho
        rw [← hA] at hm
        exact hm

theorem PC31_REACHABLE_FORWARD (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω)
    (x y : BondVertex R) (h : (openGraph R A).Reachable x y) :
    Relation.ReflTransGen (Within R ω) (boxShift R x) (boxShift R y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨PCD_BOX_SHIFT_IN_CUBE R b,
      PCD_BOX_SHIFT_IN_CUBE R c,
      (PC31_OPEN_ADJ_EQ R ω A hA b c).mp hbc⟩

theorem PC31_REACHABLE_LIFT (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω)
    (x : BondVertex R) (z : Vertex)
    (h : Relation.ReflTransGen (Within R ω) (boxShift R x) z) :
    ∃ y : BondVertex R, boxShift R y = z ∧
      (openGraph R A).Reachable x y := by
  induction h with
  | refl =>
    refine ⟨x, rfl, ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
  | @tail b c _ hbc ih =>
    obtain ⟨y,hy,hr⟩ := ih
    let w := boxUnshift R ⟨c,hbc.2.1⟩
    have hw : boxShift R w = c := PCD_BOX_SHIFT_UNSHIFT R _
    have ha : (openGraph R A).Adj y w := by
      apply (PC31_OPEN_ADJ_EQ R ω A hA y w).mpr
      rw [hy,hw]
      exact hbc.2.2
    refine ⟨w,hw,?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
    exact hr.tail ha

theorem PC31_REACHABLE_REVERSE (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω)
    (x y : BondVertex R)
    (h : Relation.ReflTransGen (Within R ω) (boxShift R x) (boxShift R y)) :
    (openGraph R A).Reachable x y := by
  obtain ⟨w,hw,hr⟩ := PC31_REACHABLE_LIFT R ω A hA x _ h
  have he := PCD_BOX_SHIFT_INJECTIVE R hw
  simpa only [he] using hr

theorem PC31_BOUNDARY_CONNECTED_EQ (R : ℕ) (ω : Configuration)
    (A : Finset (BondVertex R × BondVertex R))
    (hA : (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω) :
    boundaryConnected R A ↔ ω ∈ oneArm R := by
  constructor
  · rintro ⟨x,hx,hr⟩
    refine ⟨boxShift R x, (PCD_BOX_BOUNDARY_TRANSPORT R x).mp hx, ?_⟩
    have h := PC31_REACHABLE_FORWARD R ω A hA _ x hr
    rw [PCD_BOX_CENTER_SHIFT] at h
    exact h
  · rintro ⟨z,hz,hr⟩
    have hc : z ∈ cube R := hz.1
    let x := boxUnshift R ⟨z,hc⟩
    have hx : boxShift R x = z := PCD_BOX_SHIFT_UNSHIFT R _
    refine ⟨x, (PCD_BOX_BOUNDARY_TRANSPORT R x).mpr ?_, ?_⟩
    · rw [hx]
      exact hz
    · apply PC31_REACHABLE_REVERSE R ω A hA
      rw [PCD_BOX_CENTER_SHIFT, hx]
      exact hr

theorem PC31_LOCAL_PATTERN_EXISTS (R : ℕ) (ω : Configuration) :
    ∃ A : Finset (BondVertex R × BondVertex R),
      A ⊆ bondEdges R ∧
      (A : Set (BondVertex R × BondVertex R)) = localRestriction R ω := by
  classical
  let A := (bondEdges R).filter (fun e => e ∈ localRestriction R ω)
  refine ⟨A, Finset.filter_subset _ _, ?_⟩
  ext e
  change e ∈ A ↔ e ∈ localRestriction R ω
  simp only [A, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    have he : e ∈ bondEdges R := by
      obtain ⟨he, _⟩ := h
      exact he
    exact ⟨he,h⟩

theorem PC31_LOCAL_EVENT_TRANSPORT (R : ℕ) : LocalEventTransport R := by
  unfold LocalEventTransport
  apply Set.ext
  intro ω
  change ω ∈ oneArm R ↔ localRestriction R ω ∈ localConnectedEvent R
  rw [PC31_LOCAL_EVENT_MEM]
  constructor
  · intro h
    obtain ⟨A,hs,ha⟩ := PC31_LOCAL_PATTERN_EXISTS R ω
    exact ⟨A,hs,(PC31_BOUNDARY_CONNECTED_EQ R ω A ha).mpr h,ha⟩
  · rintro ⟨A,hs,hc,ha⟩
    exact (PC31_BOUNDARY_CONNECTED_EQ R ω A ha).mp hc

end IsingMatching.PC31Physical
