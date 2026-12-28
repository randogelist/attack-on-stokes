import RoyalCourtWOB.Spine.Orbits

/-!
Split an embedded Cantor space using its first input bit. The matching
graph has a compact parametrization even though the total functions
extending the two inverse maps are used only on their indicated domains.
-/

namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

def CantorBody (T : Set Vertex) : Prop :=
  ∃ g : Vertex → Vertex, Continuous g ∧ Function.Injective g ∧ Set.range g = T

def CantorCone (P Q : Set Vertex) (g : Vertex → Vertex) : Prop :=
  Set.BijOn g P Q ∧ ContinuousOn g P ∧
    ∃ h : Vertex → Vertex, ContinuousOn h Q ∧
      (∀ x ∈ P, h (g x) = x) ∧ (∀ y ∈ Q, g (h y) = y)

namespace CantorSplit

def prepend (b : Bool) (x : Vertex) : Vertex
  | 0 => b
  | n + 1 => x n

theorem continuous_prepend (b : Bool) : Continuous (prepend b) := by
  apply continuous_pi
  intro n
  cases n with
  | zero =>
    change Continuous (fun _ : Vertex => b)
    exact continuous_const
  | succ n =>
    change Continuous (fun x : Vertex => x n)
    exact continuous_apply n

theorem injective_prepend (b : Bool) : Function.Injective (prepend b) := by
  intro x y he
  funext n
  exact congrFun he (n + 1)

/-- Inverse continuity follows from compactness and the Hausdorff property. -/
theorem inverse_on_range {v : Vertex → Vertex}
    (hv : Continuous v) (iv : Function.Injective v) :
    ContinuousOn (Function.invFun v) (Set.range v) := by
  apply (hv.isClosedEmbedding iv).isEmbedding.continuousOn_iff.mpr
  have hid : ContinuousOn (id : Vertex → Vertex) (Set.range v) :=
    continuous_id.continuousOn
  apply hid.congr
  rintro _ ⟨x, rfl⟩
  exact congrArg v (Function.leftInverse_invFun iv x)

def send (v w : Vertex → Vertex) : Vertex → Vertex :=
  w ∘ Function.invFun v

theorem send_apply {v : Vertex → Vertex} (iv : Function.Injective v)
    (w : Vertex → Vertex) (x : Vertex) : send v w (v x) = w x :=
  congrArg w (Function.leftInverse_invFun iv x)

theorem cone {v w : Vertex → Vertex} (hv : Continuous v) (hw : Continuous w)
    (iv : Function.Injective v) (iw : Function.Injective w) :
    CantorCone (Set.range v) (Set.range w) (send v w) := by
  have hb : Set.BijOn (send v w) (Set.range v) (Set.range w) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, (send_apply iv w x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
      rw [send_apply iv w x, send_apply iv w y] at he
      exact congrArg v (iw he)
    · rintro _ ⟨y, rfl⟩
      exact ⟨v y, ⟨y, rfl⟩, send_apply iv w y⟩
  refine ⟨hb, hw.comp_continuousOn (inverse_on_range hv iv), send w v,
    hv.comp_continuousOn (inverse_on_range hw iw), ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [send_apply iv w x, send_apply iw v x]
  · rintro _ ⟨y, rfl⟩
    rw [send_apply iw v y, send_apply iv w y]

end CantorSplit

/-- Both endpoints of every new edge remain in the given embedded copy. -/
theorem split_cantor {f : Vertex → Vertex} (hf : Continuous f)
    (hi : Function.Injective f) :
    ∃ (C : LayerCode) (P Q : Set Vertex) (g : Vertex → Vertex),
      IsClosed {e | C.edge e} ∧ CantorBody P ∧ CantorBody Q ∧
      P ⊆ Set.range f ∧ Q ⊆ Set.range f ∧ Disjoint P Q ∧ CantorCone P Q g ∧
      (∀ y ∈ P, C.edge (y, g y)) ∧ ∀ x, C.endpoint x → x ∈ Set.range f := by
  let v : Vertex → Vertex := f ∘ CantorSplit.prepend false
  let w : Vertex → Vertex := f ∘ CantorSplit.prepend true
  have hv : Continuous v := hf.comp (CantorSplit.continuous_prepend false)
  have hw : Continuous w := hf.comp (CantorSplit.continuous_prepend true)
  have iv : Function.Injective v := hi.comp (CantorSplit.injective_prepend false)
  have iw : Function.Injective w := hi.comp (CantorSplit.injective_prepend true)
  have hp : Set.range v ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨CantorSplit.prepend false x, rfl⟩
  have hq : Set.range w ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨CantorSplit.prepend true x, rfl⟩
  have hd : Disjoint (Set.range v) (Set.range w) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    have h : CantorSplit.prepend true y = CantorSplit.prepend false x := hi he
    have hb : true = false := congrFun h 0
    cases hb
  have hc := CantorSplit.cone hv hw iv iw
  let C : LayerCode :=
    { source := Set.range v
      send := CantorSplit.send v w
      inj := hc.1.injOn
      separate := by
        intro x hx y hy he
        apply Set.disjoint_left.mp hd hy
        rw [← he]
        exact hc.1.1 hx }
  have hgraph : {e | C.edge e} = Set.range (fun x => (v x, w x)) := by
    apply Set.ext
    intro e
    constructor
    · intro he
      change e.1 ∈ Set.range v ∧ CantorSplit.send v w e.1 = e.2 at he
      obtain ⟨x, hx⟩ := he.1
      refine ⟨x, Prod.ext hx ?_⟩
      exact (CantorSplit.send_apply iv w x).symm.trans
        ((congrArg (CantorSplit.send v w) hx).trans he.2)
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, rfl⟩, CantorSplit.send_apply iv w x⟩
  have hclosed : IsClosed {e | C.edge e} := by
    rw [hgraph]
    exact (isCompact_range (hv.prodMk hw)).isClosed
  refine ⟨C, Set.range v, Set.range w, CantorSplit.send v w, hclosed,
    ⟨v, hv, iv, rfl⟩, ⟨w, hw, iw, rfl⟩, hp, hq, hd, hc, ?_, ?_⟩
  · exact fun _ hy => ⟨hy, rfl⟩
  · rintro x ⟨e, he, hx⟩
    rcases hx with hx | hx
    · rw [← hx]
      exact hp he.1
    · rw [← hx, ← he.2]
      exact hq (hc.1.1 he.1)

end
end RoyalCourtWOB
