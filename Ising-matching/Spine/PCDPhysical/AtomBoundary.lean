import Spine.PCDPhysical.ConditionalAdmission

/-! PC31 direct spine, finite-atom cut.  No diagonal sharpness premise.
The proof consumes only the connected cylinders needed by the threshold
receiver; full equality of the pushed-forward finite laws is not required. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable def imagePatternEmbedding (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (hA : A ⊆ bondEdges R) :
    ↥A ↪ ↥(boxBondImage R) where
  toFun a := ⟨boxBondEmbedding R ⟨a.val, hA a.property⟩, by
    classical
    unfold boxBondImage
    exact Finset.mem_map.mpr ⟨⟨a.val, hA a.property⟩, Finset.mem_attach _, rfl⟩⟩
  inj' := by
    intro a b h
    have hab := (boxBondEmbedding R).injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg Subtype.val hab)

noncomputable def imagePattern (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (hA : A ⊆ bondEdges R) :
    Finset ↥(boxBondImage R) :=
  A.attach.map (imagePatternEmbedding R A hA)

theorem PCD_IMAGE_PATTERN_CARD (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (hA : A ⊆ bondEdges R) :
    (imagePattern R A hA).card = A.card := by
  simp [imagePattern]

theorem PCD_LOCAL_ATOM_PULLBACK (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (hA : A ⊆ bondEdges R) :
    localRestriction R ⁻¹' ({(A : Set (BondVertex R × BondVertex R))} :
      Set (Set (BondVertex R × BondVertex R))) =
    restrictSet (boxBondImage R) ⁻¹'
      ({(imagePattern R A hA : Set ↥(boxBondImage R))} :
        Set (Set ↥(boxBondImage R))) := by
  classical
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    ext j
    change j.val ∈ ω ↔ j ∈ imagePattern R A hA
    constructor
    · intro hj
      have jmem := j.property
      rw [boxBondImage, Finset.mem_map] at jmem
      obtain ⟨e, _, heq⟩ := jmem
      have hLoc : e.val ∈ localRestriction R ω :=
        ⟨e.property, by rw [heq]; exact hj⟩
      rw [h] at hLoc
      have ea : e.val ∈ A := hLoc
      unfold imagePattern
      apply Finset.mem_map.mpr
      refine ⟨⟨e.val, ea⟩, Finset.mem_attach _, Subtype.ext ?_⟩
      exact heq
    · intro hj
      unfold imagePattern at hj
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hj
      have haopen : a.val ∈ localRestriction R ω := by
        rw [h]
        exact a.property
      obtain ⟨he, heopen⟩ := haopen
      have hh := congrArg Subtype.val ha
      change boxBondEmbedding R ⟨a.val,hA a.property⟩ = j.val at hh
      rw [← hh]
      exact heopen
  · intro h
    ext e
    constructor
    · rintro ⟨he, hopen⟩
      let j : ↥(boxBondImage R) := ⟨boxBondEmbedding R ⟨e,he⟩, by
        unfold boxBondImage
        exact Finset.mem_map.mpr ⟨⟨e,he⟩,Finset.mem_attach _,rfl⟩⟩
      have hj : j ∈ restrictSet (boxBondImage R) ω := hopen
      rw [h] at hj
      have hj' : j ∈ imagePattern R A hA := hj
      unfold imagePattern at hj'
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hj'
      have hh := congrArg Subtype.val ha
      change boxBondEmbedding R ⟨a.val,hA a.property⟩ =
        boxBondEmbedding R ⟨e,he⟩ at hh
      have heq := congrArg Subtype.val ((boxBondEmbedding R).injective hh)
      change a.val = e at heq
      rw [← heq]
      exact a.property
    · intro he
      let a : ↥A := ⟨e,he⟩
      let j := imagePatternEmbedding R A hA a
      have hj : j ∈ imagePattern R A hA := by
        unfold imagePattern
        exact Finset.mem_map.mpr ⟨a,Finset.mem_attach _,rfl⟩
      have hopen : j ∈ restrictSet (boxBondImage R) ω := by
        rw [h]
        exact hj
      exact ⟨hA he, hopen⟩

/-- Each local finite atom has exactly its actual ambient product mass. -/
theorem PCD_LOCAL_ATOM_WEIGHT (R : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (A : Finset (BondVertex R × BondVertex R)) (hA : A ⊆ bondEdges R) :
    (bondLaw p).real (localRestriction R ⁻¹' {(A : Set (BondVertex R × BondVertex R))}) =
      (p : ℝ)^A.card * (1-(p : ℝ))^((bondEdges R).card-A.card) := by
  classical
  rw [PCD_LOCAL_ATOM_PULLBACK R A hA]
  unfold bondLaw
  rw [PCD_SET_BERNOULLI_EVENT_PULLBACK _ _ _ (measurableSet_singleton _)]
  have hu : ((Finset.univ : Finset ↥(boxBondImage R)) : Set ↥(boxBondImage R)) =
      Set.univ := by simp
  rw [← hu, PCD_FINITE_SET_BERNOULLI_WEIGHT _ _ _ (Finset.subset_univ _)]
  simp [PCD_IMAGE_PATTERN_CARD, PCD_BOX_BOND_IMAGE_CARD]

/-- The connected atoms suffice: no general pushforward-law equality needed. -/
theorem PCD_BOUNDARY_MASS_FROM_ATOMS (R : ℕ) (p : Set.Icc (0 : ℝ) 1)
    (hgraph : LocalEventTransport R) :
    (bondLaw p).real (oneArm R) = bondW R (p : ℝ) := by
  classical
  rw [hgraph, ← map_measureReal_apply (PCD_LOCAL_RESTRICTION_MEASURABLE R)
    (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE R)]
  unfold localConnectedEvent
  have hd : Set.PairwiseDisjoint (↑(connectedPatterns R) : Set (Finset (BondVertex R × BondVertex R)))
      (fun A => ({(A : Set (BondVertex R × BondVertex R))} :
        Set (Set (BondVertex R × BondVertex R)))) := by
    intro A hA B hB hne
    exact Set.disjoint_singleton.mpr (fun h => hne (Finset.coe_injective h))
  rw [measureReal_biUnion_finset hd (fun A _ => measurableSet_singleton _)]
  trans (∑ A ∈ connectedPatterns R,
    (p : ℝ)^A.card * (1-(p : ℝ))^((bondEdges R).card-A.card))
  · apply Finset.sum_congr rfl
    intro A hA
    rw [map_measureReal_apply (PCD_LOCAL_RESTRICTION_MEASURABLE R) (measurableSet_singleton _)]
    exact PCD_LOCAL_ATOM_WEIGHT R p A
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (show A ∈
        (bondEdges R).powerset.filter (boundaryConnected R) from hA)).1)
  · unfold connectedPatterns bondW
    rw [Finset.sum_filter]

/-- Direct threshold attachment now only needs the finite graph equivalence. -/
theorem PC31_PHYSICAL_FROM_EVENT_TRANSPORT
    (hgraph : ∀ R, LocalEventTransport R) :
    pcdOrderedValue pcdBondBoxes = physicalPC31 := by
  apply PCD_PC31_PHYSICAL_ATTACHMENT
  · intro R
    rw [hgraph R]
    exact (PCD_LOCAL_CONNECTED_EVENT_MEASURABLE R).preimage
      (PCD_LOCAL_RESTRICTION_MEASURABLE R)
  · intro R p
    exact PCD_BOUNDARY_MASS_FROM_ATOMS R p (hgraph R)

end IsingMatching.PC31Physical
