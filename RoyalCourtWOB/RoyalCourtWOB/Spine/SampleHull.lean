import RoyalCourtWOB.Spine.TransportSeed

/-!
Use the same real code to recover either coordinate of an embedding's
graph. The resulting equality is for the generated class of objects,
relative to a specified collection of worlds.
-/
namespace RoyalCourtWOB.TreeBook

open Codes Fusion
set_option autoImplicit false
noncomputable section

universe u
variable {ι : Type u} [LinearOrder ι]

def graphBody (B : TreeBook ι) (i : ι) (b : Bool) : Set Vertex :=
  {w | B.imageAt i b (unpackEdge w).1 = (unpackEdge w).2}

theorem graphBody_closed (B : TreeBook ι) (i : ι) (b : Bool) :
    IsClosed (B.graphBody i b) :=
  isClosed_eq ((B.image_embedding i b).1.comp unpack_continuous.fst) unpack_continuous.snd

def mapCode (B : TreeBook ι) (i : ι) (b : Bool) : Set ℕ :=
  cylinderCode (B.graphBody i b)

/-- Every cylinder through the packed pair has a positive entry in the code. -/
def readsPair (k : Set ℕ) (x y : Vertex) : Prop :=
  ∀ c : Cell, pairVertex x y ∈ body c → Encodable.encode c ∈ k

theorem reads_mapCode (B : TreeBook ι) (i : ι) (b : Bool) (x y : Vertex) :
    readsPair (B.mapCode i b) x y ↔ B.imageAt i b x = y := by
  have hr := closed_recovery (B.graphBody_closed i b) (pairVertex x y)
  change B.imageAt i b (unpackEdge (pairVertex x y)).1 =
    (unpackEdge (pairVertex x y)).2 ↔ readsPair (B.mapCode i b) x y at hr
  rw [unpack_pair] at hr
  exact hr.symm

def realObject (x : Vertex) : Z := realCode (vertexCode x)

def sectionAt (k : Set ℕ) (reverse : Bool) (x y : Vertex) : Prop :=
  if reverse then readsPair k y x else readsPair k x y

/-- A closure law for arbitrary singleton sections of coded closed
relations. It contains no reference to the book or its samples. -/
def SolvesSections (M : Z → Prop) : Prop :=
  ∀ k, M (realCode k) → ∀ (reverse : Bool) (x y : Vertex), M (realObject x) →
    sectionAt k reverse x y → (∀ v, sectionAt k reverse x v → v = y) →
    M (realObject y)

theorem image_recovery (B : TreeBook ι) (i : ι) (b : Bool) (z : Vertex)
    {M : Z → Prop} (hs : SolvesSections M) (hc : M (realCode (B.mapCode i b))) :
    M (realObject z) ↔ M (realObject (B.imageAt i b z)) := by
  have hpair := (B.reads_mapCode i b z (B.imageAt i b z)).mpr rfl
  constructor
  · intro hz
    refine hs _ hc false z (B.imageAt i b z) hz hpair ?_
    intro v hv
    exact ((B.reads_mapCode i b z v).mp hv).symm
  · intro hy
    refine hs _ hc true (B.imageAt i b z) z hy hpair ?_
    intro v hv
    exact (B.image_embedding i b).2 ((B.reads_mapCode i b v (B.imageAt i b z)).mp hv)

/-- Intersection of the indicated worlds containing the additional real. -/
def worldHull (world : (Z → Prop) → Prop) (x : Vertex) : Z → Prop :=
  fun t => ∀ M, world M → M (realObject x) → M t

theorem sample_generated_eq {B : TreeBook ι} {a z y : Vertex}
    (hg : (B.sampleStage a z).generic y) (world : (Z → Prop) → Prop)
    (solve : ∀ M, world M → SolvesSections M)
    (old : ∀ M, world M → ∀ i b, M (realCode (B.mapCode i b))) :
    worldHull world z = worldHull world y := by
  obtain ⟨i, b, rfl⟩ := hg
  funext t
  apply propext
  constructor
  · intro ht M hm hy
    exact ht M hm ((B.image_recovery i b z (solve M hm) (old M hm i b)).mpr hy)
  · intro ht M hm hz
    exact ht M hm ((B.image_recovery i b z (solve M hm) (old M hm i b)).mp hz)

end
end RoyalCourtWOB.TreeBook
