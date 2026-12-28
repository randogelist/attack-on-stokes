import RoyalCourtWOB.Spine.Transversal
import RoyalCourtWOB.Spine.Legs

/-! A supplied well-ordered list of parametrized Cantor bodies. Every
initial segment has an explicit countable listing. No matching, freshness
or finite coloring is part of the list. -/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

universe u

structure TreeBook (ι : Type u) [LinearOrder ι] where
  wf : WellFounded (fun i j : ι => i < j)
  enumeration : InitialListings ι
  embed : ι → Vertex → Vertex
  cont : ∀ i, Continuous (embed i)
  inj : ∀ i, Function.Injective (embed i)

namespace TreeBook

variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

def past (i : ι) (p : (j : ι) → j < i → LayerCode) (n : ℕ) : LayerCode :=
  match B.enumeration.entry i n with
  | none => emptyLayer
  | some j => p j.val j.property

theorem past_closed (i : ι) (p : (j : ι) → j < i → LayerCode)
    (hc : ∀ j hj, IsClosed {e | (p j hj).edge e}) : ClosedLayers (B.past i p) := by
  intro n
  unfold past
  cases B.enumeration.entry i n with
  | none => exact emptyLayer_closed
  | some j => exact hc j.val j.property

def make (i : ι) (p : (j : ι) → j < i → LayerCode) : LayerCode :=
  CantorSplit.layer (LayerRoute.subcopy (B.past i p) (B.embed i))

def built : ι → LayerCode := B.wf.fix (C := fun _ => LayerCode) B.make

def earlier (i : ι) : ℕ → LayerCode := B.past i (fun j _ => B.built j)

def copyAt (i : ι) : Vertex → Vertex :=
  LayerRoute.subcopy (B.earlier i) (B.embed i)

theorem built_eq (i : ι) : B.built i = CantorSplit.layer (B.copyAt i) :=
  WellFounded.fix_eq (C := fun _ => LayerCode) B.wf B.make i

theorem all_closed : ClosedLayers B.built := by
  intro i
  refine B.wf.induction (C := fun k => IsClosed {e | (B.built k).edge e}) i ?_
  intro k ih
  have hc : ClosedLayers (B.earlier k) := B.past_closed k (fun j _ => B.built j) ih
  obtain ⟨hcont,hinj,_,_⟩ := LayerRoute.subcopy_spec hc (B.cont k) (B.inj k)
  rw [B.built_eq k]
  exact CantorSplit.layer_closed hcont hinj

theorem earlier_closed (i : ι) : ClosedLayers (B.earlier i) :=
  B.past_closed i (fun j _ => B.built j) (fun j _ => B.all_closed j)

theorem earlier_graph (i : ι) :
    earlierLayers B.built i = (fun e => ∃ n, (B.earlier i n).edge e) := by
  funext e
  apply propext
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨n,hn⟩ := B.enumeration.covers i j hj
    refine ⟨n, ?_⟩
    unfold earlier past
    rw [hn]
    exact he
  · rintro ⟨n,hn⟩
    unfold earlier past at hn
    cases he : B.enumeration.entry i n with
    | none => simp [he, LayerCode.edge, emptyLayer] at hn
    | some j =>
      rw [he] at hn
      exact ⟨j.val,j.property,hn⟩

theorem copy_spec (i : ι) :
    Continuous (B.copyAt i) ∧ Function.Injective (B.copyAt i) ∧
    Set.range (B.copyAt i) ⊆ Set.range (B.embed i) ∧
    ∀ x ∈ Set.range (B.copyAt i), ∀ y ∈ Set.range (B.copyAt i),
      Joined (earlierLayers B.built i) x y → x = y := by
  rw [B.earlier_graph i]
  exact LayerRoute.subcopy_spec (B.earlier_closed i) (B.cont i) (B.inj i)

theorem fresh : LayerFresh B.built := by
  intro i x y hx hy hj
  rw [B.built_eq i] at hx hy
  obtain ⟨_,hinj,_,hsep⟩ := B.copy_spec i
  exact hsep x (CantorSplit.layer_endpoint hinj hx) y (CantorSplit.layer_endpoint hinj hy) hj

def layers : MatchingLayers ι := ⟨B.built, B.fresh⟩

def unionGraph : Graph := B.layers.graph

theorem cuts : FiniteCuts B.unionGraph := B.layers.finiteCuts

theorem numeric_exclusion :
    ∀ i, ∀ m : ℕ, ∃ d : ℕ,
      FiniteRoute.widthOK B.enumeration (FiniteRoute.projections B.built) i m d = true :=
  (FiniteRoute.numeric_iff_fresh B.enumeration (FiniteRoute.projections_accurate B.built)
    B.all_closed).mpr B.fresh

end TreeBook
end
end RoyalCourtWOB
