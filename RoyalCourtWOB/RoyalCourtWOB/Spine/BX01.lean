import RoyalCourtWOB.Spine.TapeWorld

/-!
BX01. Reading a product name on a sequence of finite fronts.
The fusion limit and the ground coding operations are explicit inputs.
The finite sweep, density, coverage, regularity transfer and tape
approximation are proved below. Products use one branch per coordinate.
-/
namespace RoyalCourtWOB.ProductModel

open Codes
set_option autoImplicit false
noncomputable section

universe v w

variable {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}

abbrev Branches (old : Family) := OldIndex old → Vertex

/-- Conditions can be ground tree codes. Their bodies are interpreted
on current reals. Only the finite-prefix lifting property is used. -/
structure ProductSpace (old : Family) (Q : Type v) (N : Type w) where
  body : Q → OldIndex old → Set Vertex
  useCoord : N → ℕ → OldIndex old
  reading : N → BinaryReading
  liftPrefix : ∀ q i x, x ∈ body q i → ∀ d : ℕ,
    ∃ y ∈ body q i, old (vertexCode y) ∧ ∀ j < d, y j = x j

namespace ProductSpace

variable (S : ProductSpace old Q N)

def below (q p : Q) : Prop := ∀ i, S.body q i ⊆ S.body p i

def tapes (q : Q) (a : N) : Set Tape :=
  {u | ∃ x : Branches old, (∀ i, x i ∈ S.body q i ∧ old (vertexCode (x i))) ∧
    u = x ∘ S.useCoord a}

def digits : DigitOrder Q N where
  stronger := S.below
  bit q a n b := ∀ u ∈ S.tapes q a, (S.reading a).out u n = b

theorem approximate (q : Q) (x : Branches old) (hx : ∀ i, x i ∈ S.body q i)
    (a : N) (d : ℕ) : ∃ u ∈ S.tapes q a, RectAgree d u (x ∘ S.useCoord a) := by
  have hl := fun i => S.liftPrefix q i (x i) (hx i) d
  let y : Branches old := fun i => Classical.choose (hl i)
  have h := fun i => Classical.choose_spec (hl i)
  exact ⟨y ∘ S.useCoord a, ⟨y, fun i => ⟨(h i).1, (h i).2.1⟩, rfl⟩,
    fun k _ j hj => (h (S.useCoord a k)).2.2 j hj⟩

/-- The assignments used by tapes need only be coordinatewise old.
Any intermediate test domain dense on the same finite windows gives
the same digit relation, even when coordinates are repeated. -/
theorem bit_iff (q : Q) (a : N) (n : ℕ) (b : Bool) :
    S.digits.bit q a n b ↔
      ∀ x : Branches old, (∀ i, x i ∈ S.body q i) →
        (S.reading a).out (x ∘ S.useCoord a) n = b := by
  constructor
  · intro h x hx
    obtain ⟨d,hd⟩ := (S.reading a).window n
    obtain ⟨u,hu,he⟩ := S.approximate q x hx a d
    exact (hd u _ he).symm.trans (h u hu)
  · rintro h _ ⟨x,hx,rfl⟩
    exact h x (fun i => (hx i).1)

end ProductSpace

/-- Genericity for the old coded dense families only. -/
structure ProductPoint (S : ProductSpace old Q N) where
  branch : Branches old
  filter : Set Q
  coded : Set Q → Prop
  lies : ∀ q ∈ filter, ∀ i, branch i ∈ S.body q i
  directed : ∀ p ∈ filter, ∀ q ∈ filter, ∃ r ∈ filter, S.below r p ∧ S.below r q
  up : ∀ q p, q ∈ filter → S.below q p → p ∈ filter
  hull : ∀ D, coded D → coded {q | ∃ p ∈ D, S.below q p}
  meet : ∀ D, coded D → S.digits.DenseDigits D → ∃ q ∈ filter, q ∈ D

variable {S : ProductSpace old Q N} {α : Type}

/-- A front indexed by natural codes. A patch strengthens the shared
state of the whole product. Settled decisions survive further patches.
A cell can be used several times in the list. -/
structure FrontRound (H : ProductPoint S) (target : α) where
  start : Q
  cells : List ℕ
  select : Branches old → ℕ
  active : select H.branch ∈ cells
  valid : Q → Prop
  init : valid start
  patch : Q → ℕ → Q
  value : Q → ℕ → α
  settled : Q → ℕ → Prop
  graft : ∀ q, valid q → ∀ c ∈ cells, valid (patch q c) ∧
    S.below (patch q c) q ∧ settled (patch q c) c ∧
    ∀ i, settled q i → settled (patch q c) i
  sound : ∀ q, valid q → q ∈ H.filter → settled q (select H.branch) →
    value q (select H.branch) = target

namespace FrontRound

variable {H : ProductPoint S} {x : α} (F : FrontRound H x)

def sweep (cs : List ℕ) : Q := cs.foldr (fun c q => F.patch q c) F.start

theorem sweep_spec (cs : List ℕ) (sub : ∀ i ∈ cs, i ∈ F.cells) :
    F.valid (F.sweep cs) ∧ S.below (F.sweep cs) F.start ∧
    ∀ i ∈ cs, F.settled (F.sweep cs) i := by
  induction cs with
  | nil => exact ⟨F.init, fun _ => Set.Subset.rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨hv,hle,hs⟩ := ih (fun i hi => sub i (List.mem_cons.mpr (Or.inr hi)))
    obtain ⟨h,hh,hc,hkeep⟩ := F.graft _ hv c (sub c (by simp))
    refine ⟨h, fun i => Set.Subset.trans (hh i) (hle i), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact hc
    · exact hkeep i (hs i hm)

def finish : Q := F.sweep F.cells

def table (y : Branches old) : α := F.value F.finish (F.select y)

theorem at_generic (h : F.finish ∈ H.filter) : F.table H.branch = x := by
  obtain ⟨hv,_,hs⟩ := F.sweep_spec F.cells (fun _ hi => hi)
  exact F.sound _ hv h (hs _ F.active)

end FrontRound

/-- A ground plan for the name of a sequence. The limit operation
is required only on the chosen ground runs, never on a new sequence.
The lower bound must refine every completed front. -/
structure ReadPlan (H : ProductPoint S) (x : ℕ → α) where
  round : Q → ∀ n, FrontRound H (x n)
  first : ∀ p, (round p 0).start = p
  nextStart : ∀ p n, (round p (n+1)).start = (round p n).finish
  limit : Q → Q
  fusion : ∀ p n, S.below (limit p) (round p n).finish
  oldRange : H.coded (Set.range limit)

namespace ReadPlan

variable {H : ProductPoint S} {x : ℕ → α} (D : ReadPlan H x)

theorem dense : S.digits.DenseDigits (Set.range D.limit) := by
  intro p
  refine ⟨D.limit p, ?_, p, rfl⟩
  have h := ((D.round p 0).sweep_spec (D.round p 0).cells (fun _ hi => hi)).2.1
  rw [D.first p] at h
  exact fun i => Set.Subset.trans (D.fusion p 0 i) (h i)

theorem read : ∃ p : Q, ∀ n, (D.round p n).table H.branch = x n := by
  obtain ⟨_,hg,p,rfl⟩ := H.meet _ D.oldRange D.dense
  exact ⟨p,fun n => (D.round p n).at_generic (H.up _ _ hg (D.fusion p n))⟩

end ReadPlan

/-- Coding concerns all inputs to a front table, not just the value
of one name at the generic point. For ordinal names, regularity is
only required for ground lists of potential answers. -/
structure GroundReadings (H : ProductPoint S) where
  bits : ∀ x : Vertex, ReadPlan H x
  encode : ∀ (x : Vertex) (p : Q), ∃ a : N, ∀ y : Branches old, ∀ n,
    (S.reading a).out (y ∘ S.useCoord a) n = ((bits x).round p n).table y
  ordinals : ∀ x : ℕ → OldIndex old, ReadPlan H x
  groundList : (ℕ → List (OldIndex old)) → Prop
  labels : ∀ x p, groundList (fun n =>
    let F := (ordinals x).round p n
    F.cells.map (F.value F.finish))
  regular : ∀ u, groundList u → ∃ j, ∀ n, ∀ i ∈ u n, i < j

namespace GroundReadings

variable {H : ProductPoint S} (D : GroundReadings H)

include D in
theorem covers (x : Vertex) :
    ∃ a, (S.reading a).out (H.branch ∘ S.useCoord a) = x := by
  obtain ⟨p,hp⟩ := (D.bits x).read
  obtain ⟨a,ha⟩ := D.encode x p
  exact ⟨a,funext (fun n => (ha H.branch n).trans (hp n))⟩

include D in
theorem bounded (x : ℕ → OldIndex old) : ∃ j, ∀ n, x n < j := by
  obtain ⟨p,hp⟩ := (D.ordinals x).read
  obtain ⟨j,hj⟩ := D.regular _ (D.labels x p)
  refine ⟨j,fun n => hj n _ ?_⟩
  let F := (D.ordinals x).round p n
  exact List.mem_map.mpr ⟨F.select H.branch, F.active, hp n⟩

def world : TapeWorld old S.digits where
  branch := H.branch
  useCoord := S.useCoord
  reading := S.reading
  covers := D.covers
  bounded := D.bounded
  generic := H.filter
  coded := H.coded
  refl := fun _ _ => Set.Subset.rfl
  trans := fun _ _ _ h g i => Set.Subset.trans (h i) (g i)
  upwards := H.up
  openCode := H.hull
  meetsOpen := fun E h d _ => H.meet E h d
  groundTapes := S.tapes
  approx := fun q h => S.approximate q H.branch (H.lies q h)
  forced := fun _ _ _ _ h => h

end GroundReadings

theorem BX01 {H : ProductPoint S} (D : GroundReadings H) :
    (∀ x, ∃ a, D.world.readName a = x) ∧
    (∀ f : ℕ → OldIndex old, ∃ i, ∀ n, f n < i) :=
  ⟨D.covers, D.bounded⟩

end
end RoyalCourtWOB.ProductModel
