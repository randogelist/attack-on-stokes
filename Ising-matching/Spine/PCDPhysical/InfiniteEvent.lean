import Spine.PCDPhysical.BoundaryMass

/-! S05: first exit, nested one-arm events, and the infinite cluster
intersection for the actual independent lattice model. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory

theorem PCD_CUBE_MONO {R S : ℕ} (h : R ≤ S) : cube R ⊆ cube S := by
  intro x hx i
  have hh := hx i
  omega

theorem PCD_ZERO_IN_CUBE (R : ℕ) : (0 : Vertex) ∈ cube R := by
  intro i
  change -(R : ℤ) ≤ 0 ∧ 0 ≤ (R : ℤ)
  omega

theorem PCD_CUBE_FINITE (R : ℕ) : (cube R).Finite := by
  letI : Finite (cube R) := Finite.of_equiv (BondVertex R) (boxVertexEquiv R)
  exact Set.toFinite _

/-- With both endpoints inside D, retain the original relation. -/
def Inside {V : Type*} (D : Set V) (r : V → V → Prop) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ r x y

theorem PCD_FIRST_EXIT {V : Type*} {D : Set V} {r : V → V → Prop}
    {x y : V} (hpath : Relation.ReflTransGen r x y)
    (hx : x ∈ D) (hy : y ∉ D) :
    ∃ a ∈ D, ∃ b ∉ D, Relation.ReflTransGen (Inside D r) x a ∧ r a b := by
  classical
  have hprefix : ∀ {z}, Relation.ReflTransGen r x z →
      (z ∈ D ∧ Relation.ReflTransGen (Inside D r) x z) ∨
      ∃ a ∈ D, ∃ b ∉ D, Relation.ReflTransGen (Inside D r) x a ∧ r a b := by
    intro z hz
    induction hz with
    | refl => exact Or.inl ⟨hx,.refl⟩
    | @tail a b hpre hab ih =>
      rcases ih with ⟨ha,hpa⟩ | he
      · by_cases hb : b ∈ D
        · exact Or.inl ⟨hb,hpa.tail ⟨ha,hb,hab⟩⟩
        · exact Or.inr ⟨a,ha,b,hb,hpa,hab⟩
      · exact Or.inr he
  exact (hprefix hpath).resolve_left (fun h => hy h.1)

theorem PCD_WITHIN_FORGET (R : ℕ) (ω : Configuration) {x y : Vertex}
    (h : Relation.ReflTransGen (Within R ω) x y) : Connected ω x y := by
  induction h with
  | refl => exact .refl
  | tail hpre hab ih => exact ih.tail hab.2.2

theorem PCD_EXIT_HITS_BOUNDARY (R : ℕ) (ω : Configuration) {x y : Vertex}
    (hx : x ∈ cube R) (hy : y ∉ cube R) (hxy : OpenAdj ω x y) :
    x ∈ boundary R := by
  classical
  refine ⟨hx, ?_⟩
  have hnot : ¬ ∀ i, -(R : ℤ) ≤ y i ∧ y i ≤ (R : ℤ) := hy
  obtain ⟨i,hi⟩ := not_forall.mp hnot
  have hxi := hx i
  rcases hxy with ⟨k, rfl, hk⟩ | ⟨k,hk,hopen⟩
  · by_cases hki : k = i
    · subst k
      simp [step] at hi
      refine ⟨i,Or.inr ?_⟩
      omega
    · simp [step, hki] at hi
      omega
  · subst x
    by_cases hki : k = i
    · subst k
      simp [step] at hxi
      refine ⟨i,Or.inl ?_⟩
      simp [step]
      omega
    · simp [step, hki] at hxi
      omega

theorem PCD_ONE_ARM_OF_OUTSIDE (R : ℕ) (ω : Configuration) {x : Vertex}
    (h : Connected ω (0 : Vertex) x) (hx : x ∉ cube R) :
    ω ∈ oneArm R := by
  obtain ⟨a,ha,b,hb,hpath,hab⟩ :=
    PCD_FIRST_EXIT h (PCD_ZERO_IN_CUBE R) hx
  exact ⟨a,PCD_EXIT_HITS_BOUNDARY R ω ha hb hab,hpath⟩

theorem PCD_BOUNDARY_EVENTS_ANTITONE : Antitone oneArm := by
  intro R S hRS ω hω
  by_cases he : R = S
  · simpa [he] using hω
  have hlt : R < S := lt_of_le_of_ne hRS he
  obtain ⟨x,hx,hpath⟩ := hω
  have hout : x ∉ cube R := by
    intro hin
    obtain ⟨i,hi⟩ := hx.2
    have hh := hin i
    omega
  exact PCD_ONE_ARM_OF_OUTSIDE R ω (PCD_WITHIN_FORGET S ω hpath) hout

theorem PCD_ORIGIN_INFINITE_SUBSET_ONE_ARM (R : ℕ) :
    infiniteOrigin ⊆ oneArm R := by
  intro ω hω
  have hinf : (originCluster ω).Infinite := hω
  have hnot : ¬ originCluster ω ⊆ cube R := fun hsub =>
    hinf ((PCD_CUBE_FINITE R).subset hsub)
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp hnot
  exact PCD_ONE_ARM_OF_OUTSIDE R ω hx hout

/-- Any finite vertex set is contained strictly inside a sufficiently
large centered box. This excludes every sufficiently large boundary. -/
theorem PCD_FINITE_VERTEX_BOUND (A : Set Vertex) (hA : A.Finite) :
    ∃ R : ℕ, ∀ x ∈ A, ∀ i : Fin 3,
      -(R : ℤ) < x i ∧ x i < (R : ℤ) := by
  classical
  let T := hA.toFinset.product (Finset.univ : Finset (Fin 3))
  let M := T.sup (fun xi => Int.natAbs (xi.1 xi.2))
  refine ⟨M+1, ?_⟩
  intro x hx i
  have hmem : (x,i) ∈ T := Finset.mem_product.mpr ⟨hA.mem_toFinset.mpr hx,Finset.mem_univ _⟩
  have hb : Int.natAbs (x i) ≤ M := by
    change (fun xi : Vertex × Fin 3 => Int.natAbs (xi.1 xi.2)) (x,i) ≤
      T.sup (fun xi : Vertex × Fin 3 => Int.natAbs (xi.1 xi.2))
    exact Finset.le_sup (f := fun xi : Vertex × Fin 3 => Int.natAbs (xi.1 xi.2)) hmem
  have hcast : ((x i).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast hb
  have hu : x i ≤ ((x i).natAbs : ℤ) := Int.le_natAbs
  have hl : -x i ≤ ((x i).natAbs : ℤ) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -x i))
  omega

theorem PCD_ORIGIN_INFINITE_EQ_IINTER :
    infiniteOrigin = ⋂ n : ℕ, oneArm (n+1) := by
  classical
  ext ω
  constructor
  · intro h
    exact Set.mem_iInter.mpr (fun n => PCD_ORIGIN_INFINITE_SUBSET_ONE_ARM (n+1) h)
  · intro h
    change (originCluster ω).Infinite
    by_contra hn
    have hf : (originCluster ω).Finite := by
      exact not_not.mp hn
    obtain ⟨R,hR⟩ := PCD_FINITE_VERTEX_BOUND _ hf
    obtain ⟨x,hx,hpath⟩ := Set.mem_iInter.mp h R
    have hxC : x ∈ originCluster ω := PCD_WITHIN_FORGET (R+1) ω hpath
    obtain ⟨i,hi⟩ := hx.2
    have hb := hR x hxC i
    omega

end IsingMatching.PC31Physical
