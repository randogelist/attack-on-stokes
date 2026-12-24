import Spine.BondAlgebraicRealization
import Spine.BondFactorization
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Topology
namespace IsingMatching

theorem FINITE_PIVOTAL_EXISTS {E : Type*} [DecidableEq E]
    (S : Finset E) (event : Finset E → Prop)
    (hzero : ¬ event ∅) (hfull : event S) :
    ∃ A : Finset E, ∃ e : E, A ⊆ S ∧ e ∈ S ∧ e ∉ A ∧
      ¬ event A ∧ event (insert e A) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hzero hfull).elim
  | @insert e S he ih =>
    by_cases hs : event S
    · obtain ⟨A,a,hA,ha,hna,h0,h1⟩ := ih hs
      exact ⟨A,a,hA.trans (Finset.subset_insert _ _),
        Finset.mem_insert_of_mem ha,hna,h0,h1⟩
    · exact ⟨S,e,Finset.subset_insert _ _,Finset.mem_insert_self _ _,he,hs,hfull⟩

theorem BOND_PIVOTAL_EXISTS (R : ℕ) (hR : 0 < R) :
    ∃ A : Finset (BondVertex R × BondVertex R), ∃ e : BondVertex R × BondVertex R,
      A ⊆ bondEdges R ∧ e ∈ bondEdges R ∧ e ∉ A ∧
      ¬ boundaryConnected R A ∧ boundaryConnected R (insert e A) :=
  FINITE_PIVOTAL_EXISTS (bondEdges R) (boundaryConnected R)
    (BOND_EMPTY_DISCONNECTED R hR) (BOND_FULL_CONNECTED R)

theorem BOND_OPEN_GRAPH_MONO (R : ℕ)
    {A B : Finset (BondVertex R × BondVertex R)} (hAB : A ⊆ B) :
    openGraph R A ≤ openGraph R B := by
  intro x y h
  exact ⟨h.1,h.2.imp (fun hxy => hAB hxy) (fun hyx => hAB hyx)⟩

theorem BOND_CONNECTIVITY_MONO (R : ℕ)
    {A B : Finset (BondVertex R × BondVertex R)} (hAB : A ⊆ B)
    (hA : boundaryConnected R A) : boundaryConnected R B := by
  obtain ⟨x,hx,hr⟩ := hA
  exact ⟨x,hx,hr.mono (BOND_OPEN_GRAPH_MONO R hAB)⟩

noncomputable def bondIndicator (R : ℕ) (A : Finset (BondVertex R × BondVertex R)) : ℝ := by
  classical
  exact if boundaryConnected R A then 1 else 0
noncomputable def bondEdgeDifference (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) : ℝ :=
  bondIndicator R (insert e A) - bondIndicator R A

theorem BOND_EDGE_DIFFERENCE_NONNEG (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) : 0 ≤ bondEdgeDifference R A e := by
  classical
  unfold bondEdgeDifference bondIndicator
  by_cases h : boundaryConnected R A
  · have hi := BOND_CONNECTIVITY_MONO R (Finset.subset_insert e A) h
    simp [h,hi]
  · by_cases hi : boundaryConnected R (insert e A) <;> simp [h,hi]

theorem BOND_PIVOTAL_DIFFERENCE (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) (hzero : ¬ boundaryConnected R A)
    (hone : boundaryConnected R (insert e A)) : bondEdgeDifference R A e = 1 := by
  classical
  simp [bondEdgeDifference,bondIndicator,hzero,hone]

theorem BOND_CONFIGURATION_WEIGHT_POS (m k : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < p^k * (1-p)^(m-k) :=
  mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

end IsingMatching

namespace IsingMatching

def pc31BoundaryReachable (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x : BondVertex R) : Prop :=
  ∃ y : BondVertex R, IsingCriticality.OnBoxBoundary 3 R y ∧
    (openGraph R A).Reachable x y

def pc31BoundaryCluster (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) : Set (BondVertex R) :=
  {x | ¬ pc31BoundaryReachable R A x}

theorem PC31_CENTER_CLUSTER_IFF (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) :
    IsingCriticality.boxCenter 3 R ∈ pc31BoundaryCluster R A ↔
      ¬ boundaryConnected R A := Iff.rfl

theorem PC31_BOUNDARY_REACHABLE_PROPAGATE (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R)
    (hxy : (openGraph R A).Reachable x y)
    (hy : pc31BoundaryReachable R A y) :
    pc31BoundaryReachable R A x := by
  obtain ⟨z, hz, hyz⟩ := hy
  exact ⟨z, hz, hxy.trans hyz⟩

theorem PC31_CLUSTER_ADJ_CLOSED (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hy : y ∉ pc31BoundaryCluster R A) :
    ¬ (openGraph R A).Adj x y := by
  classical
  intro hxy
  have hy' : pc31BoundaryReachable R A y := by
    by_contra hn
    exact hy hn
  exact hx (PC31_BOUNDARY_REACHABLE_PROPAGATE R A x y hxy.reachable hy')

theorem PC31_CLUSTER_CROSSING_CLOSED (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hy : y ∉ pc31BoundaryCluster R A) :
    (x,y) ∉ A ∧ (y,x) ∉ A := by
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  have hc := PC31_CLUSTER_ADJ_CLOSED R A x y hx hy
  exact ⟨fun he => hc ⟨hne, Or.inl he⟩, fun he => hc ⟨hne, Or.inr he⟩⟩

end IsingMatching

namespace IsingMatching

theorem PC31_CLUSTER_DISJOINT_BOUNDARY (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A) :
    ¬ IsingCriticality.OnBoxBoundary 3 R x := by
  intro hb
  exact hx ⟨x, hb, SimpleGraph.Reachable.refl x⟩

theorem PC31_CLUSTER_REACHABLE_CONFINED (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hxy : (openGraph R A).Reachable x y) :
    y ∈ pc31BoundaryCluster R A := by
  intro hy
  exact hx (PC31_BOUNDARY_REACHABLE_PROPAGATE R A x y hxy hy)

noncomputable def pc31InternalEdges (R : ℕ) (K : Set (BondVertex R)) :
    Finset (BondVertex R × BondVertex R) := by
  classical
  exact (bondEdges R).filter (fun e => e.1 ∈ K ∧ e.2 ∈ K)

theorem PC31_INTERNAL_EDGES_SUBSET (R : ℕ) (K : Set (BondVertex R)) :
    pc31InternalEdges R K ⊆ bondEdges R := by
  classical
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem PC31_INTERNAL_EXTERNAL_PARTITION (R : ℕ) (K : Set (BondVertex R)) :
    Disjoint (pc31InternalEdges R K) (bondEdges R \ pc31InternalEdges R K) ∧
    pc31InternalEdges R K ∪ (bondEdges R \ pc31InternalEdges R K) = bondEdges R := by
  classical
  constructor
  · exact Finset.disjoint_left.mpr (fun e hi ho => (Finset.mem_sdiff.mp ho).2 hi)
  · ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hs := PC31_INTERNAL_EDGES_SUBSET R K
    constructor
    · rintro (hi | ho)
      · exact hs hi
      · exact ho.1
    · intro he
      by_cases hi : e ∈ pc31InternalEdges R K
      · exact Or.inl hi
      · exact Or.inr ⟨he, hi⟩

end IsingMatching

namespace IsingMatching

theorem PC31_CLUSTER_ADJ_MEM_IFF (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R)
    (hxy : (openGraph R A).Adj x y) :
    x ∈ pc31BoundaryCluster R A ↔ y ∈ pc31BoundaryCluster R A := by
  constructor
  · intro hx
    exact PC31_CLUSTER_REACHABLE_CONFINED R A x y hx hxy.reachable
  · intro hy
    exact PC31_CLUSTER_REACHABLE_CONFINED R A y x hy hxy.symm.reachable

theorem PC31_EXTERNAL_ADJ_TRANSPORT (R : ℕ)
    (A A' : Finset (BondVertex R × BondVertex R))
    (K : Set (BondVertex R))
    (hA : A ⊆ bondEdges R) (hA' : A' ⊆ bondEdges R)
    (hagree : A \ pc31InternalEdges R K = A' \ pc31InternalEdges R K)
    (x y : BondVertex R) (hx : x ∉ K) :
    (openGraph R A).Adj x y ↔ (openGraph R A').Adj x y := by
  classical
  have hxy : (x,y) ∉ pc31InternalEdges R K := by
    intro h
    exact hx (Finset.mem_filter.mp h).2.1
  have hyx : (y,x) ∉ pc31InternalEdges R K := by
    intro h
    exact hx (Finset.mem_filter.mp h).2.2
  have hm (e : BondVertex R × BondVertex R)
      (he : e ∉ pc31InternalEdges R K) : e ∈ A ↔ e ∈ A' := by
    have hh := congrArg (fun S : Finset (BondVertex R × BondVertex R) => e ∈ S) hagree
    simpa [Finset.mem_sdiff, he] using Iff.of_eq hh
  change (x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A)) ↔
    (x ≠ y ∧ ((x,y) ∈ A' ∨ (y,x) ∈ A'))
  rw [hm (x,y) hxy, hm (y,x) hyx]

end IsingMatching

namespace IsingMatching

theorem PC31_RELATION_PATH_TRANSPORT {V : Type*}
    (r s : V → V → Prop) (P : V → Prop)
    (hclosed : ∀ x y, P x → r x y → P y)
    (htransport : ∀ x y, P x → r x y → s x y)
    {x y : V} (hx : P x) (h : Relation.ReflTransGen r x y) :
    P y ∧ Relation.ReflTransGen s x y := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail hxy hyz ih =>
    exact ⟨hclosed _ _ ih.1 hyz, ih.2.tail (htransport _ _ ih.1 hyz)⟩

end IsingMatching

namespace IsingMatching

theorem PC31_CLUSTER_CROSSING_PRESERVED (R : ℕ)
    (A A' : Finset (BondVertex R × BondVertex R))
    (hA : A ⊆ bondEdges R) (hA' : A' ⊆ bondEdges R)
    (hagree : A \ pc31InternalEdges R (pc31BoundaryCluster R A) =
      A' \ pc31InternalEdges R (pc31BoundaryCluster R A))
    (x y : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hy : y ∉ pc31BoundaryCluster R A) :
    ¬ (openGraph R A').Adj x y := by
  intro hxy
  have hyx : (openGraph R A').Adj y x := hxy.symm
  have ht := PC31_EXTERNAL_ADJ_TRANSPORT R A A'
    (pc31BoundaryCluster R A) hA hA' hagree y x hy
  exact PC31_CLUSTER_ADJ_CLOSED R A x y hx hy (ht.mpr hyx).symm

theorem PC31_CLUSTER_REGION_PRESERVED (R : ℕ)
    (A A' : Finset (BondVertex R × BondVertex R))
    (hA : A ⊆ bondEdges R) (hA' : A' ⊆ bondEdges R)
    (hagree : A \ pc31InternalEdges R (pc31BoundaryCluster R A) =
      A' \ pc31InternalEdges R (pc31BoundaryCluster R A))
    (x y : BondVertex R)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hxy : (openGraph R A').Adj x y) :
    y ∈ pc31BoundaryCluster R A := by
  classical
  by_contra hy
  exact PC31_CLUSTER_CROSSING_PRESERVED R A A' hA hA' hagree x y hx hy hxy

end IsingMatching

namespace IsingMatching

theorem PC31_GRAPH_REACHABLE_TRANSPORT {V : Type*}
    (G H : SimpleGraph V) (P : V → Prop)
    (hc : ∀ x y, P x → G.Adj x y → P y)
    (ht : ∀ x y, P x → G.Adj x y → H.Adj x y)
    {x y : V} (hx : P x) (h : G.Reachable x y) :
    P y ∧ H.Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨hx, SimpleGraph.Reachable.refl _⟩
  | cons ha w ih =>
    have hh := ih (hc _ _ hx ha)
    exact ⟨hh.1, (ht _ _ hx ha).reachable.trans hh.2⟩

theorem PC31_CLUSTER_INTERNAL_INVARIANCE (R : ℕ)
    (A A' : Finset (BondVertex R × BondVertex R))
    (hA : A ⊆ bondEdges R) (hA' : A' ⊆ bondEdges R)
    (hagree : A \ pc31InternalEdges R (pc31BoundaryCluster R A) =
      A' \ pc31InternalEdges R (pc31BoundaryCluster R A)) :
    pc31BoundaryCluster R A' = pc31BoundaryCluster R A := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hn
    have hr : pc31BoundaryReachable R A x := by
      by_contra hh
      exact hn hh
    obtain ⟨y, hy, hxy⟩ := hr
    have ht := PC31_GRAPH_REACHABLE_TRANSPORT
      (openGraph R A) (openGraph R A')
      (fun z => z ∉ pc31BoundaryCluster R A)
      (fun u v hu huv => fun hv =>
        hu ((PC31_CLUSTER_ADJ_MEM_IFF R A u v huv).mpr hv))
      (fun u v hu huv =>
        (PC31_EXTERNAL_ADJ_TRANSPORT R A A'
          (pc31BoundaryCluster R A) hA hA' hagree u v hu).mp huv)
      hn hxy
    exact hx ⟨y, hy, ht.2⟩
  · intro hx hr
    obtain ⟨y, hy, hxy⟩ := hr
    have ht := PC31_GRAPH_REACHABLE_TRANSPORT
      (openGraph R A') (openGraph R A')
      (fun z => z ∈ pc31BoundaryCluster R A)
      (fun u v hu huv =>
        PC31_CLUSTER_REGION_PRESERVED R A A' hA hA' hagree u v hu huv)
      (fun _ _ _ huv => huv)
      hx hxy
    exact PC31_CLUSTER_DISJOINT_BOUNDARY R A y ht.1 hy

end IsingMatching

namespace IsingMatching

noncomputable def pc31ClusterIndicator (R : ℕ)
    (K : Set (BondVertex R))
    (A : Finset (BondVertex R × BondVertex R)) : ℝ := by
  classical
  exact if pc31BoundaryCluster R A = K then 1 else 0

theorem PC31_CLUSTER_EQ_LOCAL (R : ℕ)
    (K : Set (BondVertex R))
    (A A' : Finset (BondVertex R × BondVertex R))
    (hA : A ⊆ bondEdges R) (hA' : A' ⊆ bondEdges R)
    (hagree : A \ pc31InternalEdges R K = A' \ pc31InternalEdges R K) :
    pc31BoundaryCluster R A = K ↔ pc31BoundaryCluster R A' = K := by
  constructor
  · intro h
    have hh := PC31_CLUSTER_INTERNAL_INVARIANCE R A A' hA hA'
      (by rw [h]; exact hagree)
    exact hh.trans h
  · intro h
    have hh := PC31_CLUSTER_INTERNAL_INVARIANCE R A' A hA' hA
      (by rw [h]; exact hagree.symm)
    exact hh.trans h

theorem PC31_CLUSTER_INDICATOR_LOCAL (R : ℕ)
    (K : Set (BondVertex R))
    (A : Finset (BondVertex R × BondVertex R))
    (hA : A ⊆ bondEdges R) :
    pc31ClusterIndicator R K A =
      pc31ClusterIndicator R K
        (A ∩ (bondEdges R \ pc31InternalEdges R K)) := by
  classical
  let B := A ∩ (bondEdges R \ pc31InternalEdges R K)
  have hB : B ⊆ bondEdges R := by
    intro e he
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1
  have hh : A \ pc31InternalEdges R K = B \ pc31InternalEdges R K := by
    ext e
    simp only [B, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨⟨ha, hA ha, hn⟩, hn⟩
    · rintro ⟨⟨ha, _, _⟩, hn⟩
      exact ⟨ha, hn⟩
  have he := PC31_CLUSTER_EQ_LOCAL R K A B hA hB hh
  change pc31ClusterIndicator R K A = pc31ClusterIndicator R K B
  by_cases h : pc31BoundaryCluster R A = K
  · simp [pc31ClusterIndicator, h, he.mp h]
  · have hn : pc31BoundaryCluster R B ≠ K := fun hb => h (he.mpr hb)
    simp [pc31ClusterIndicator, h, hn]

end IsingMatching

namespace IsingMatching

noncomputable def pc31RestrictedConnection (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R)
    (A : Finset (BondVertex R × BondVertex R)) : ℝ := by
  classical
  exact if x ∈ K ∧ y ∈ K ∧
    (openGraph R (A ∩ pc31InternalEdges R K)).Reachable x y then 1 else 0

theorem PC31_RESTRICTED_CONNECTION_LOCAL (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R)
    (A : Finset (BondVertex R × BondVertex R)) :
    pc31RestrictedConnection R K x y A =
      pc31RestrictedConnection R K x y (A ∩ pc31InternalEdges R K) := by
  classical
  have hh : (A ∩ pc31InternalEdges R K) ∩ pc31InternalEdges R K =
      A ∩ pc31InternalEdges R K := by
    ext e
    simp [Finset.mem_inter, and_assoc]
  unfold pc31RestrictedConnection
  rw [hh]

end IsingMatching

namespace IsingMatching

theorem PC31_CROSSING_PIVOTAL (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R))
    (x y : BondVertex R)
    (ho : IsingCriticality.boxCenter 3 R ∈ pc31BoundaryCluster R A)
    (hx : x ∈ pc31BoundaryCluster R A)
    (hy : y ∉ pc31BoundaryCluster R A)
    (hr : (openGraph R A).Reachable (IsingCriticality.boxCenter 3 R) x) :
    (x,y) ∉ A ∧ bondEdgeDifference R A (x,y) = 1 := by
  classical
  have hn := (PC31_CLUSTER_CROSSING_CLOSED R A x y hx hy).1
  have hne : x ≠ y := fun h => hy (h ▸ hx)
  have hreach : pc31BoundaryReachable R A y := by
    by_contra h
    exact hy h
  obtain ⟨z, hz, hyz⟩ := hreach
  have hm := BOND_OPEN_GRAPH_MONO R (Finset.subset_insert (x,y) A)
  have he : (openGraph R (insert (x,y) A)).Adj x y :=
    ⟨hne, Or.inl (Finset.mem_insert_self _ _)⟩
  refine ⟨hn, BOND_PIVOTAL_DIFFERENCE R A (x,y)
    ((PC31_CENTER_CLUSTER_IFF R A).mp ho) ?_⟩
  exact ⟨z, hz, (hr.mono hm).trans (he.reachable.trans (hyz.mono hm))⟩

end IsingMatching

namespace IsingMatching

theorem PC31_CROSSING_INDICATOR_DOMINATION (R : ℕ)
    (K : Set (BondVertex R))
    (A : Finset (BondVertex R × BondVertex R))
    (x y : BondVertex R)
    (ho : IsingCriticality.boxCenter 3 R ∈ K)
    (hx : x ∈ K) (hy : y ∉ K) :
    pc31ClusterIndicator R K A *
      pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x A
      ≤ bondEdgeDifference R A (x,y) := by
  classical
  by_cases hk : pc31BoundaryCluster R A = K
  · by_cases hr : (openGraph R (A ∩ pc31InternalEdges R K)).Reachable
        (IsingCriticality.boxCenter 3 R) x
    · have hm : A ∩ pc31InternalEdges R K ⊆ A :=
        fun _ he => (Finset.mem_inter.mp he).1
      have hp := PC31_CROSSING_PIVOTAL R A x y
        (hk.symm ▸ ho) (hk.symm ▸ hx) (hk.symm ▸ hy)
        (hr.mono (BOND_OPEN_GRAPH_MONO R hm))
      simp [pc31ClusterIndicator, pc31RestrictedConnection, hk, ho, hx, hr, hp.2]
    · simpa [pc31ClusterIndicator, pc31RestrictedConnection, hk, hr] using
        BOND_EDGE_DIFFERENCE_NONNEG R A (x,y)
  · simpa [pc31ClusterIndicator, hk] using
      BOND_EDGE_DIFFERENCE_NONNEG R A (x,y)

end IsingMatching

namespace IsingMatching

open scoped BigOperators

theorem PC31_CLUSTER_EXCLUSIVE_SUM (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R))
    (J : Finset (Set (BondVertex R)))
    (g : Set (BondVertex R) → ℝ) :
    (∑ K ∈ J, pc31ClusterIndicator R K A * g K) =
      if pc31BoundaryCluster R A ∈ J then g (pc31BoundaryCluster R A) else 0 := by
  classical
  by_cases h : pc31BoundaryCluster R A ∈ J
  · rw [if_pos h]
    rw [Finset.sum_eq_single (pc31BoundaryCluster R A)]
    · simp [pc31ClusterIndicator]
    · intro K hK hn
      simp [pc31ClusterIndicator, Ne.symm hn]
    · intro hn
      exact (hn h).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro K hK
    have hn : pc31BoundaryCluster R A ≠ K := fun he => h (he.symm ▸ hK)
    simp [pc31ClusterIndicator, hn]

theorem PC31_CROSSING_SUM_DOMINATION (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R))
    (J : Finset (Set (BondVertex R))) (x y : BondVertex R)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K ∧ x ∈ K ∧ y ∉ K) :
    (∑ K ∈ J, pc31ClusterIndicator R K A *
      pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x A)
      ≤ bondEdgeDifference R A (x,y) := by
  classical
  rw [PC31_CLUSTER_EXCLUSIVE_SUM]
  split_ifs with h
  · obtain ⟨ho, hx, hy⟩ := hJ _ h
    have hh := PC31_CROSSING_INDICATOR_DOMINATION R
      (pc31BoundaryCluster R A) A x y ho hx hy
    simpa [pc31ClusterIndicator] using hh
  · exact BOND_EDGE_DIFFERENCE_NONNEG R A (x,y)

end IsingMatching

namespace IsingMatching

theorem PC31_EDGE_DIFFERENCE_SWAP (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R)) (x y : BondVertex R) :
    bondEdgeDifference R A (x,y) = bondEdgeDifference R A (y,x) := by
  classical
  have hg : openGraph R (insert (x,y) A) = openGraph R (insert (y,x) A) := by
    ext u v
    change (u ≠ v ∧ ((u,v) ∈ insert (x,y) A ∨ (v,u) ∈ insert (x,y) A)) ↔
      (u ≠ v ∧ ((u,v) ∈ insert (y,x) A ∨ (v,u) ∈ insert (y,x) A))
    simp only [Finset.mem_insert, Prod.mk.injEq]
    tauto
  have hb : boundaryConnected R (insert (x,y) A) ↔
      boundaryConnected R (insert (y,x) A) := by
    unfold boundaryConnected
    rw [hg]
  unfold bondEdgeDifference bondIndicator
  rw [propext hb]

end IsingMatching

namespace IsingMatching

noncomputable def pc31CrossingConnection (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R)
    (A : Finset (BondVertex R × BondVertex R)) : ℝ := by
  classical
  exact if x ∈ K ∧ y ∉ K then
    pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x A
  else if y ∈ K ∧ x ∉ K then
    pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) y A
  else 0

theorem PC31_COMBINED_CROSSING_DOMINATION (R : ℕ)
    (K : Set (BondVertex R))
    (A : Finset (BondVertex R × BondVertex R))
    (x y : BondVertex R)
    (ho : IsingCriticality.boxCenter 3 R ∈ K) :
    pc31ClusterIndicator R K A * pc31CrossingConnection R K x y A
      ≤ bondEdgeDifference R A (x,y) := by
  classical
  unfold pc31CrossingConnection
  split_ifs with hxy hyx
  · exact PC31_CROSSING_INDICATOR_DOMINATION R K A x y ho hxy.1 hxy.2
  · rw [PC31_EDGE_DIFFERENCE_SWAP R A x y]
    exact PC31_CROSSING_INDICATOR_DOMINATION R K A y x ho hyx.1 hyx.2
  · rw [mul_zero]
    exact BOND_EDGE_DIFFERENCE_NONNEG R A (x,y)

end IsingMatching

namespace IsingMatching

open scoped BigOperators

theorem PC31_COMBINED_CROSSING_LOCAL (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R)
    (A : Finset (BondVertex R × BondVertex R)) :
    pc31CrossingConnection R K x y A =
      pc31CrossingConnection R K x y (A ∩ pc31InternalEdges R K) := by
  classical
  unfold pc31CrossingConnection
  split_ifs
  · exact PC31_RESTRICTED_CONNECTION_LOCAL R K (IsingCriticality.boxCenter 3 R) x A
  · exact PC31_RESTRICTED_CONNECTION_LOCAL R K (IsingCriticality.boxCenter 3 R) y A
  · rfl

theorem PC31_COMBINED_CROSSING_SUM_DOMINATION (R : ℕ)
    (A : Finset (BondVertex R × BondVertex R))
    (J : Finset (Set (BondVertex R))) (x y : BondVertex R)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K) :
    (∑ K ∈ J, pc31ClusterIndicator R K A * pc31CrossingConnection R K x y A)
      ≤ bondEdgeDifference R A (x,y) := by
  classical
  rw [PC31_CLUSTER_EXCLUSIVE_SUM]
  split_ifs with h
  · have hh := PC31_COMBINED_CROSSING_DOMINATION R
      (pc31BoundaryCluster R A) A x y (hJ _ h)
    simpa [pc31ClusterIndicator] using hh
  · exact BOND_EDGE_DIFFERENCE_NONNEG R A (x,y)

end IsingMatching
