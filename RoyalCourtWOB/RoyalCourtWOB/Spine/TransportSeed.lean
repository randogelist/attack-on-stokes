import RoyalCourtWOB.Spine.CylinderExample

/-!
Use the tree order, with refinement given by inclusion of bodies. Pulling
back a dense family of trees gives a dense open family in this order.
The sampled branches inherit the meeting property from one seed.
-/
namespace RoyalCourtWOB.TreeBook

open Codes Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

universe u
variable {ι : Type u} [LinearOrder ι]

/-- Only three operations need to preserve old body codes. Listing a
subcopy is required only for coded bodies which are Cantor copies. -/
structure SeedGeometry (B : TreeBook ι) where
  start : Nonempty ι
  coded : Set Vertex → Prop
  forward : ∀ i b j, coded (B.imageAt i b '' Set.range (B.embed j))
  backward : ∀ i b j, Set.range (B.embed j) ⊆ Set.range (B.imageAt i b) →
    coded (B.imageAt i b ⁻¹' Set.range (B.embed j))
  restrict : ∀ j c, coded (Set.range (B.embed j ∘ CylinderExample.appendBits c))
  listed : ∀ K, coded K → CantorBody K → ∃ j, Set.range (B.embed j) ⊆ K

theorem image_body (B : TreeBook ι) (i : ι) (b : Bool) (j : ι) :
    CantorBody (B.imageAt i b '' Set.range (B.embed j)) := by
  obtain ⟨hc, hi⟩ := B.image_embedding i b
  refine ⟨B.imageAt i b ∘ B.embed j, hc.comp (B.cont j), hi.comp (B.inj j), ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨B.embed j x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

theorem preimage_body (B : TreeBook ι) (i : ι) (b : Bool) (j : ι)
    (hs : Set.range (B.embed j) ⊆ Set.range (B.imageAt i b)) :
    CantorBody (B.imageAt i b ⁻¹' Set.range (B.embed j)) := by
  obtain ⟨g, hg, hleft, hright⟩ := (B.image_cone i b).2.2
  have hm : Set.MapsTo (B.embed j) Set.univ (Set.range (B.imageAt i b)) := by
    intro x _
    exact hs ⟨x, rfl⟩
  have hc : Continuous (g ∘ B.embed j) :=
    continuousOn_univ.mp (hg.comp (B.cont j).continuousOn hm)
  have he (x : Vertex) : B.imageAt i b (g (B.embed j x)) = B.embed j x :=
    hright _ (hs ⟨x, rfl⟩)
  refine ⟨g ∘ B.embed j, hc, ?_, ?_⟩
  · intro x y heq
    exact B.inj j ((he x).symm.trans ((congrArg (B.imageAt i b) heq).trans (he y)))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (he x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (congrArg g hx).trans (hleft y (Set.mem_univ _))⟩

variable {S : Stage}

/-- Openness here is downward closure in the forcing order. -/
def RefinementOpen (D : Set (FirstTree S)) : Prop :=
  ∀ T ∈ D, ∀ U : FirstTree S, U.val ⊆ T.val → U ∈ D

def pullTrees (f : Vertex → Vertex) (D : Set (FirstTree S)) : Set (FirstTree S) :=
  {T | ∃ U ∈ D, Set.MapsTo f T.val U.val}

theorem pullTrees_open (f : Vertex → Vertex) (D : Set (FirstTree S)) :
    RefinementOpen (pullTrees f D) := by
  rintro T ⟨U, hu, hm⟩ V hv
  refine ⟨U, hu, ?_⟩
  intro x hx
  exact hm (hv hx)

variable {B : TreeBook ι} {a z : Vertex}

abbrev SampleTree (B : TreeBook ι) (a z : Vertex) := FirstTree (B.sampleStage a z)

theorem SeedGeometry.pull_dense (G : SeedGeometry B) (i : ι) (b : Bool)
    {D : Set (SampleTree B a z)} (hd : TreeDense (S := B.sampleStage a z) D) :
    TreeDense (S := B.sampleStage a z) (pullTrees (S := B.sampleStage a z) (B.imageAt i b) D) := by
  intro T
  obtain ⟨j, hj⟩ := T.property
  obtain ⟨l, hl⟩ := G.listed _ (G.forward i b j) (B.image_body i b j)
  let V : SampleTree B a z := ⟨Set.range (B.embed l), ⟨l, rfl⟩⟩
  obtain ⟨U, hu, hdu⟩ := hd V
  obtain ⟨k, hk⟩ := U.property
  have hs : Set.range (B.embed k) ⊆ B.imageAt i b '' Set.range (B.embed j) := by
    rw [hk]
    intro x hx
    exact hl (hu hx)
  have hr : Set.range (B.embed k) ⊆ Set.range (B.imageAt i b) := by
    intro x hx
    obtain ⟨y, _, he⟩ := hs hx
    exact ⟨y, he⟩
  obtain ⟨t, ht⟩ := G.listed _ (G.backward i b k hr) (B.preimage_body i b k hr)
  refine ⟨⟨Set.range (B.embed t), ⟨t, rfl⟩⟩, ?_, U, hdu, ?_⟩
  · intro x hx
    have hfx : B.imageAt i b x ∈ Set.range (B.embed k) := ht hx
    obtain ⟨w, hw, he⟩ := hs hfx
    have hwe : w = x := (B.image_embedding i b).2 he
    rw [← hj, ← hwe]
    exact hw
  · intro x hx
    rw [← hk]
    exact ht hx

theorem sample_misses (T : SampleTree B a z) (y : Vertex) (hy : y ∉ T.val) :
    ∃ d : ℕ, ∀ x ∈ T.val, snapshot x d ≠ snapshot y d := by
  obtain ⟨j, hj⟩ := T.property
  have hc : IsClosed T.val := by
    rw [← hj]
    exact (isCompact_range (B.cont j)).isClosed
  by_contra hn
  apply hy
  apply (closed_recovery hc y).mpr
  intro c hcy
  apply (mem_cylinderCode T.val c).mpr
  by_contra hempty
  apply hn
  refine ⟨c.1, ?_⟩
  intro x hx he
  have ht : trunc c.1 x = trunc c.1 y :=
    funext (fun k => snapshot_agree he k.val k.isLt)
  exact hempty ⟨x, hx, (show c.2 = trunc c.1 y from hcy).trans ht.symm⟩

private theorem snapshot_of_agree {x y : Vertex} {d : ℕ}
    (h : PathTest.agree d y x) : snapshot x d = snapshot y d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg₂ List.cons h.2.symm (ih h.1)

theorem SeedGeometry.restrictPrefix (G : SeedGeometry B) (T : SampleTree B a z)
    (y : Vertex) (hy : y ∈ T.val) (d : ℕ) :
    ∃ U : SampleTree B a z, U.val ⊆ T.val ∧ ∀ x ∈ U.val, snapshot x d = snapshot y d := by
  obtain ⟨j, hj⟩ := T.property
  rw [← hj] at hy
  obtain ⟨v, hv⟩ := hy
  have ho := (agree_clopen d y).isOpen.preimage (B.cont j)
  have hm : PathTest.agree d y (B.embed j v) := PathTest.agree_of_eq d _ _ hv.symm
  obtain ⟨c, hc⟩ := CylinderExample.open_has_cell (x := v) ho hm
  have hbody : CantorBody (Set.range (B.embed j ∘ CylinderExample.appendBits c)) :=
    ⟨_, (B.cont j).comp (CylinderExample.append_continuous c),
      (B.inj j).comp (CylinderExample.append_inj c), rfl⟩
  obtain ⟨t, ht⟩ := G.listed _ (G.restrict j c) hbody
  refine ⟨⟨Set.range (B.embed t), ⟨t, rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := ht hx
    rw [← hj]
    exact ⟨CylinderExample.appendBits c w, hw⟩
  · intro x hx
    obtain ⟨w, hw⟩ := ht hx
    rw [← hw]
    exact snapshot_of_agree (hc (CylinderExample.append_mem c ⟨w, rfl⟩))

theorem SeedGeometry.sides_dense (G : SeedGeometry B) (T : SampleTree B a z) :
    TreeDense (S := B.sampleStage a z) (treeSides (S := B.sampleStage a z) T) := by
  intro U
  by_cases h : U.val ⊆ T.val
  · exact ⟨U, Set.Subset.rfl, Or.inl h⟩
  have hx : ∃ x ∈ U.val, x ∉ T.val := by
    by_contra hn
    apply h
    intro x hu
    by_contra ht
    exact hn ⟨x, hu, ht⟩
  obtain ⟨x, hu, ht⟩ := hx
  obtain ⟨d, hd⟩ := sample_misses (B := B) (a := a) (z := z) T x ht
  obtain ⟨V, hv, he⟩ := G.restrictPrefix (a := a) (z := z) U x hu d
  refine ⟨V, hv, Or.inr (Set.disjoint_left.mpr ?_)⟩
  intro w hw hwt
  exact hd w hwt (he w hw)

theorem SeedGeometry.pair_dense (G : SeedGeometry B) (T U : SampleTree B a z) :
    TreeDense (S := B.sampleStage a z)
      (treeSides (S := B.sampleStage a z) T ∩ treeSides (S := B.sampleStage a z) U) := by
  intro X
  obtain ⟨Y, hy, hyt⟩ := G.sides_dense (a := a) (z := z) T X
  obtain ⟨V, hv, hvu⟩ := G.sides_dense (a := a) (z := z) U Y
  refine ⟨V, ?_, ?_, hvu⟩
  · intro x hx
    exact hy (hv hx)
  change Y.val ⊆ T.val ∨ Disjoint Y.val T.val at hyt
  rcases hyt with h | h
  · left
    intro x hx
    exact h (hv hx)
  · refine Or.inr (Set.disjoint_left.mpr ?_)
    intro x hx hxt
    exact Set.disjoint_left.mp h (hv hx) hxt

/-- The source seed meets coded dense open sets. Pullback coding is a
closure requirement on the code families, independent of meeting them. -/
structure SeedTransport (B : TreeBook ι) (a z : Vertex) where
  geometry : SeedGeometry B
  source : Set (SampleTree B a z) → Prop
  target : Set (SampleTree B a z) → Prop
  pulls : ∀ i b D, target D → source (pullTrees (S := B.sampleStage a z) (B.imageAt i b) D)
  pairs : ∀ T U : SampleTree B a z,
    target (treeSides (S := B.sampleStage a z) T ∩ treeSides (S := B.sampleStage a z) U)
  seed : ∀ D, source D → TreeDense (S := B.sampleStage a z) D →
    RefinementOpen (S := B.sampleStage a z) D →
    ∃ T ∈ D, z ∈ T.val

namespace SeedTransport

variable (R : SeedTransport B a z)

theorem sample_meets (y : Vertex) (hg : (B.sampleStage a z).generic y)
    (D : Set (SampleTree B a z)) (ht : R.target D)
    (hd : TreeDense (S := B.sampleStage a z) D) :
    ∃ T : SampleTree B a z, y ∈ T.val ∧ T ∈ D := by
  obtain ⟨i, b, rfl⟩ := hg
  obtain ⟨T, ⟨U, hu, hm⟩, hz⟩ := R.seed _ (R.pulls i b D ht)
    (R.geometry.pull_dense (a := a) (z := z) i b hd)
    (pullTrees_open (S := B.sampleStage a z) (B.imageAt i b) D)
  exact ⟨U, hm hz, hu⟩

private theorem below_of_side {y : Vertex} {T U : SampleTree B a z}
    (ht : y ∈ T.val) (hu : y ∈ U.val)
    (h : U ∈ treeSides (S := B.sampleStage a z) T) : U.val ⊆ T.val := by
  change U.val ⊆ T.val ∨ Disjoint U.val T.val at h
  rcases h with h | h
  · exact h
  · exact (Set.disjoint_left.mp h hu ht).elim

include R in
theorem directed (y : Vertex) (hg : (B.sampleStage a z).generic y)
    (T U : SampleTree B a z) (ht : y ∈ T.val) (hu : y ∈ U.val) :
    ∃ V : SampleTree B a z, y ∈ V.val ∧ V.val ⊆ T.val ∧ V.val ⊆ U.val := by
  obtain ⟨V, hv, hvt, hvu⟩ := R.sample_meets y hg _ (R.pairs T U)
    (R.geometry.pair_dense (a := a) (z := z) T U)
  exact ⟨V, hv, below_of_side (T := T) (U := V) ht hv hvt,
    below_of_side (T := U) (U := V) hu hv hvu⟩

/-- The remaining bit-specific inputs concern only coding, monotonicity,
and soundness. The branch filter is the set of listed bodies through y. -/
def firstBit (P : Vertex → Prop) (forces : SampleTree B a z → Prop)
    (mono : ∀ T U : SampleTree B a z, U.val ⊆ T.val → forces T → forces U)
    (hdecision : R.target (treeDecisions (S := B.sampleStage a z) forces))
    (yes : ∀ y, (B.sampleStage a z).generic y → ∀ T : SampleTree B a z,
      y ∈ T.val → forces T → P y)
    (no : ∀ y, (B.sampleStage a z).generic y → ∀ T : SampleTree B a z,
      y ∈ T.val → (∀ U : SampleTree B a z, U.val ⊆ T.val → ¬ forces U) → ¬ P y) :
    FirstStageBit (B.sampleStage a z) P where
  start := by
    obtain ⟨i⟩ := R.geometry.start
    exact ⟨⟨Set.range (B.embed i), ⟨i, rfl⟩⟩⟩
  misses := sample_misses (B := B) (a := a) (z := z)
  restrictPrefix := R.geometry.restrictPrefix (a := a) (z := z)
  member y T := y ∈ T.val
  through := fun _ _ _ h => h
  directed := R.directed
  coded := R.target
  meets := R.sample_meets
  sidesCoded := by
    intro T
    simpa only [Set.inter_self] using R.pairs T T
  forces := forces
  monotone := mono
  decisionsCoded := hdecision
  yes := yes
  no := no

end SeedTransport
end
end RoyalCourtWOB.TreeBook
