import RoyalCourtWOB.Spine.BX09
import RoyalCourtWOB.Spine.PerRecipe

/-!
BX11. Optional route to the existing cut interface. After factoring out
one coordinate last, the remaining tail is the one-point order. The
truth lemma and coding of first-stage decisions remain explicit inputs.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified TreeBook
set_option autoImplicit false
noncomputable section

universe u v w

/-- After evaluating the last coordinate there is only one condition. -/
def terminalOrder (p : Prop) : BitForcing Unit where
  stronger _ _ := True
  refl _ := True.intro
  trans _ _ _ _ _ := True.intro
  positive _ := p
  persist _ _ _ hp := hp

def terminalMoves (p : Prop) : (terminalOrder p).Moves where
  allowed f := f = id
  compatible := fun _ _ => ⟨id, (), rfl, True.intro, True.intro⟩
  invariant := fun _ _ _ hp => hp

def terminalGeneric (p : Prop) : GenericBit (terminalOrder p) p where
  filterSet := Set.univ
  marked := fun _ : Unit => p
  internalSet _ := True
  directed := fun _ _ _ _ => ⟨(), Set.mem_univ _, True.intro, True.intro⟩
  meets := by
    intro D _ hd
    obtain ⟨r, _, hr⟩ := hd ()
    exact ⟨r, Set.mem_univ _, hr⟩
  coded := True.intro
  sound := fun _ h => h
  refineMark := fun _ hp => ⟨(), True.intro, hp⟩
  value := by
    constructor
    · exact fun hp => ⟨(), Set.mem_univ _, hp⟩
    · rintro ⟨_, _, hp⟩
      exact hp

variable {ι : Type u} [LinearOrder ι]
    {B : TreeBook ι} {a z : Vertex} {E : Atoms} {t : Recipe}

namespace QueryLaw

variable {C : Coordinate B a z} (K : QueryLaw C E t)

/-- These two requirements come from monotonicity and definability of
the forcing relation. The direct SampleReads proof needs neither. -/
structure DecisionData : Prop where
  monotone : ∀ T U : SampleTree B a z, U.val ⊆ T.val → K.forces T → K.forces U
  coded : C.coded (treeDecisions (S := B.sampleStage a z) K.forces)

theorem negative (d : K.DecisionData) (y : Vertex) (hy : (B.sampleStage a z).generic y)
    (T : SampleTree B a z) (ht : y ∈ T.val)
    (hn : ∀ U : SampleTree B a z, U.val ⊆ T.val → ¬ K.forces U) :
    ¬ t.query E (pairVertex a y) := by
  intro hp
  obtain ⟨U, hu, hf⟩ := (K.at_sample y hy).mp hp
  obtain ⟨V, _, hvt, hvu⟩ := C.transport.directed y hy T U ht hu
  exact hn V hvt (d.monotone U V hvu hf)

/-- Build both decision directions from the isolated-coordinate truth
lemma. The one-point order merely records the resulting assertion. -/
def toTermForcing (d : K.DecisionData) : TermForcing C.transport E t where
  Condition _ := Unit
  tail y := terminalOrder (t.query E (pairVertex a y))
  move y _ := terminalMoves (t.query E (pairVertex a y))
  interpretation y _ := ⟨terminalGeneric (t.query E (pairVertex a y))⟩
  forces := K.forces
  monotone := d.monotone
  decisionCode := d.coded
  yes := by
    intro y hy T ht hf
    exact ⟨(), (K.at_sample y hy).mpr ⟨T, ht, hf⟩⟩
  no := by
    rintro y hy T ht hn ⟨_, hp⟩
    exact K.negative d y hy T ht hn hp

end QueryLaw

variable {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {P : DigitOrder Q N}
    {W : TapeWorld old P} {L : InitialListings (OldIndex old)}

/-- The coordinate filter and its coded families are fixed before
quantifying over all available recipes. A fresh choice per formula
alone does not supply this stronger input. -/
def FactoredCuts (W : TapeWorld old P) (L : InitialListings (OldIndex old))
    (B : TreeBook ι) (E : Atoms) : Prop :=
  ∀ j : OldIndex old,
    ∃ C : Coordinate B (W.earlierCode L j) (W.branch j),
      ∀ t : Recipe, W.AvailableAt t.inputs j →
        ∃ K : QueryLaw C E t, K.DecisionData

theorem cut_of_factored (h : FactoredCuts W L B E) (j : OldIndex old) :
    Nonempty (Cut W L (fun _ => B) j E) := by
  obtain ⟨C, hc⟩ := h j
  refine ⟨⟨C.transport, ?_⟩⟩
  intro t ht
  obtain ⟨K, d⟩ := hc t ht
  exact ⟨K.toTermForcing d⟩

theorem cofinalCuts_of_factored (h : FactoredCuts W L B E) :
    CofinalCuts W L (fun _ => B) E :=
  fun i => ⟨i, le_rfl, cut_of_factored h i⟩

theorem perRecipe_of_factored (h : FactoredCuts W L B E) :
    PerRecipe W L (fun _ => B) E :=
  (cofinalCuts_of_factored h).individual

/-- The same data imply the shorter route without passing through
TermForcing or CofinalCuts. -/
theorem fresh_of_factored (h : FactoredCuts W L B E) : FreshReadings B E := by
  intro t
  obtain ⟨n, _⟩ := W.covers (fun _ => false)
  obtain ⟨j, _, hj⟩ := W.finite_cut t.inputs (W.useCoord n 0)
  obtain ⟨C, hc⟩ := h j
  obtain ⟨K, _⟩ := hc t hj
  exact ⟨W.earlierCode L j, W.branch j, C, ⟨K⟩⟩

end
end RoyalCourtWOB.ProductModel
