import RoyalCourtWOB.Spine.OneClock
import RoyalCourtWOB.Spine.TransferObjects

/-! The stage may depend on the syntax and the ordinal parameters,
even after fixing the bound on all real parameters. -/
namespace RoyalCourtWOB.Codes.Ramified

open TreeBook
set_option autoImplicit false
noncomputable section

universe u v w

variable {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {ι : Type u} [LinearOrder ι]
    {P : DigitOrder Q N}

def PerRecipe (W : TapeWorld old P) (L : InitialListings (OldIndex old))
    (books : Vertex → TreeBook ι) (E : Atoms) : Prop :=
  ∀ t : Recipe, ∃ j, W.AvailableAt t.inputs j ∧
      ∃ R : SeedTransport (books (W.earlierCode L j))
      (W.earlierCode L j) (W.branch j), Nonempty (TermForcing R E t)

variable {W : TapeWorld old P} {L : InitialListings (OldIndex old)}
    {books : Vertex → TreeBook ι} {E : Atoms}

theorem CofinalCuts.individual (h : CofinalCuts W L books E) :
    PerRecipe W L books E := by
  intro t
  obtain ⟨a,_⟩ := W.covers (fun _ => false)
  obtain ⟨j,_,hj,hr⟩ := h.at_term (W.useCoord a 0) t
  exact ⟨j,hj,hr⟩

theorem PerRecipe.readings (h : PerRecipe W L books E) :
    SampleReads (model E) books := by
  intro U hu _
  obtain ⟨t,ht⟩ := query_recipe hu
  obtain ⟨j,_,R,⟨K⟩⟩ := h t
  obtain ⟨T⟩ := K.first.start
  refine ⟨W.earlierCode L j,W.branch j,⟨T.val,T.property⟩,?_⟩
  rw [← ht]
  exact K.open_query

theorem PerRecipe.blocks (h : PerRecipe W L books E)
    (shared : SharedReals (model E))
    (member : model E (familyCode (edgeFilter (bookGraph books)))) :
    Obstruction (model E) (familyCode (edgeFilter (bookGraph books))) :=
  obstruction_of_samples shared member h.readings

theorem obstruction_per_recipe {R : RequestCodes old Q N}
    (h : PerRecipe W L books (fixedData R P books).lang) :
    Obstruction (fixedData R P books).universeClass
      (familyCode (edgeFilter (bookGraph books))) :=
  h.blocks (fixedData R P books).fragment.shared (internal_filter books R P)

end
end RoyalCourtWOB.Codes.Ramified
