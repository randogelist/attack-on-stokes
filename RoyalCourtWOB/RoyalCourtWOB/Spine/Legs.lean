import RoyalCourtWOB.Spine.CantorSplit

/-! The matching on a Cantor copy is determined by the parametrization.
An empty layer is also used for unoccupied predecessor slots. -/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

def emptyLayer : LayerCode where
  source := ∅
  send := id
  inj := by
    intro x hx
    exact (Set.notMem_empty x hx).elim
  separate := by
    intro x hx
    exact (Set.notMem_empty x hx).elim

theorem emptyLayer_closed : IsClosed {e | emptyLayer.edge e} := by
  have he : {e | emptyLayer.edge e} = (∅ : Set Edge) := by
    ext e
    simp [LayerCode.edge, emptyLayer]
  rw [he]
  exact isClosed_empty

namespace CantorSplit

def leg (f : Vertex → Vertex) (b : Bool) : Vertex → Vertex :=
  f ∘ prepend b

theorem leg_inj {f : Vertex → Vertex} (hi : Function.Injective f) (b : Bool) :
    Function.Injective (leg f b) := hi.comp (injective_prepend b)

theorem leg_disjoint {f : Vertex → Vertex} (hi : Function.Injective f) :
    Disjoint (Set.range (leg f false)) (Set.range (leg f true)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have h : prepend true y = prepend false x := hi he
  have hbit : true = false := congrFun h 0
  cases hbit

def validLayer (f : Vertex → Vertex) (hi : Function.Injective f) : LayerCode where
  source := Set.range (leg f false)
  send := send (leg f false) (leg f true)
  inj := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [send_apply (leg_inj hi false), send_apply (leg_inj hi false)] at h
    exact congrArg (leg f false) (leg_inj hi true h)
  separate := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [send_apply (leg_inj hi false)] at h
    exact Set.disjoint_left.mp (leg_disjoint hi) ⟨y,rfl⟩ ⟨x,h⟩

def layer (f : Vertex → Vertex) : LayerCode := by
  classical
  exact if hi : Function.Injective f then validLayer f hi else emptyLayer

theorem layer_edges {f : Vertex → Vertex} (hi : Function.Injective f) (e : Edge) :
    (layer f).edge e ↔ ∃ x, (leg f false x, leg f true x) = e := by
  classical
  unfold layer
  rw [dif_pos hi]
  change (e.1 ∈ Set.range (leg f false) ∧ send (leg f false) (leg f true) e.1 = e.2) ↔ _
  constructor
  · rintro ⟨⟨x,hx⟩, hy⟩
    refine ⟨x, Prod.ext hx ?_⟩
    exact (send_apply (leg_inj hi false) (leg f true) x).symm.trans
      ((congrArg (send (leg f false) (leg f true)) hx).trans hy)
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩, send_apply (leg_inj hi false) _ x⟩

theorem layer_closed {f : Vertex → Vertex} (hf : Continuous f) (hi : Function.Injective f) :
    IsClosed {e | (layer f).edge e} := by
  have he : {e | (layer f).edge e} = Set.range (fun x => (leg f false x, leg f true x)) :=
    Set.ext (fun e => layer_edges hi e)
  rw [he]
  have h₀ : Continuous (leg f false) := hf.comp (continuous_prepend false)
  have h₁ : Continuous (leg f true) := hf.comp (continuous_prepend true)
  exact (isCompact_range (h₀.prodMk h₁)).isClosed

theorem layer_endpoint {f : Vertex → Vertex} (hi : Function.Injective f)
    {x : Vertex} (hx : (layer f).endpoint x) : x ∈ Set.range f := by
  obtain ⟨e, he, hx⟩ := hx
  obtain ⟨y,rfl⟩ := (layer_edges hi e).mp he
  rcases hx with h | h
  · exact ⟨prepend false y,h⟩
  · exact ⟨prepend true y,h⟩

theorem layer_hits {f : Vertex → Vertex} (hi : Function.Injective f) (z : Vertex) :
    (layer f).edge (leg f false z, leg f true z) :=
  (layer_edges hi _).mpr ⟨z,rfl⟩

end CantorSplit
end
end RoyalCourtWOB
