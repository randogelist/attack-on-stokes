import RoyalCourtWOB.Spine.TailMove

/-! Synchronize the positive tower and negative reading on the same
coordinate list. There is no separate map assigning supports to sets in
the model and no assumed representation of ultrafilter membership. -/
namespace RoyalCourtWOB.Codes.Ramified

open TreeBook
set_option autoImplicit false
noncomputable section

universe u v w

variable {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {ι : Type u} [LinearOrder ι]
    {P : DigitOrder Q N}

structure Cut (W : TapeWorld old P) (L : InitialListings (OldIndex old))
    (books : Vertex → TreeBook ι) (i : OldIndex old) (E : Atoms) where
  transport : SeedTransport (books (W.earlierCode L i)) (W.earlierCode L i) (W.branch i)
  interpret : ∀ t : Recipe, W.AvailableAt t.inputs i → Nonempty (TermForcing transport E t)

/-- Cofinal availability is enough. An admissible cut may be taken
after the bound on the real parameters. -/
def CofinalCuts (W : TapeWorld old P) (L : InitialListings (OldIndex old))
    (books : Vertex → TreeBook ι) (E : Atoms) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ Nonempty (Cut W L books j E)

variable {W : TapeWorld old P} {L : InitialListings (OldIndex old)}
    {books : Vertex → TreeBook ι} {E : Atoms}

theorem later {xs : List Vertex} {i j : OldIndex old} (h : W.AvailableAt xs i)
    (hij : i ≤ j) : W.AvailableAt xs j := by
  intro x hx
  obtain ⟨a,ha,hu⟩ := h x hx
  exact ⟨a,ha,fun n => lt_of_lt_of_le (hu n) hij⟩

theorem CofinalCuts.at_term (h : CofinalCuts W L books E)
    (start : OldIndex old) (t : Recipe) :
    ∃ j, start ≤ j ∧ W.AvailableAt t.inputs j ∧
      ∃ R : SeedTransport (books (W.earlierCode L j)) (W.earlierCode L j) (W.branch j),
        Nonempty (TermForcing R E t) := by
  obtain ⟨i,hi,ht⟩ := W.finite_cut t.inputs start
  obtain ⟨j,hj,⟨c⟩⟩ := h i
  have ha := later ht hj
  exact ⟨j,le_trans hi hj,ha,c.transport,c.interpret t ha⟩

theorem CofinalCuts.readings (h : CofinalCuts W L books E)
    (start : OldIndex old) : SampleReads (model E) books := by
  intro U hu _
  obtain ⟨t,ht⟩ := query_recipe hu
  obtain ⟨j,_,_,R,⟨K⟩⟩ := h.at_term start t
  obtain ⟨T⟩ := K.first.start
  refine ⟨W.earlierCode L j,W.branch j,⟨T.val,T.property⟩,?_⟩
  rw [← ht]
  exact K.open_query

/-- This diagnosis does not use a model of the positive construction.
Any coded ultrafilter extension supplies one finite recipe that fails
the proposed interpretation at every sufficiently late cut. -/
theorem late_failure (W : TapeWorld old P) (L : InitialListings (OldIndex old))
    (start : OldIndex old) {U : Family} (hm : model E (familyCode U)) (hu : Ultra U)
    (ext : ExtendsFamily (edgeFilter (bookGraph books)) U) :
    ∃ (t : Recipe) (i : OldIndex old), t.query E = readColor U ∧
      ∀ j, i ≤ j → W.AvailableAt t.inputs j ∧
        ∀ R : SeedTransport (books (W.earlierCode L j)) (W.earlierCode L j) (W.branch j),
          ¬ Nonempty (TermForcing R E t) := by
  obtain ⟨t,ht⟩ := query_recipe hm
  obtain ⟨i,_,hi⟩ := W.finite_cut t.inputs start
  refine ⟨t,i,ht,?_⟩
  intro j hj
  refine ⟨later hi hj,?_⟩
  rintro R ⟨K⟩
  obtain ⟨T⟩ := K.first.start
  obtain ⟨e,he,hc⟩ := sampled_conflict books (W.earlierCode L j) (W.branch j)
    (t.query E) ⟨T.val,T.property⟩ K.open_query
  rw [ht] at hc
  exact color_of_extension hu ext e he hc

theorem starting_index (R : RequestCodes old Q N) (W : TapeWorld old P) :
    Nonempty (OldIndex old) := by
  obtain ⟨a,_⟩ := W.covers (fun _ => false)
  exact ⟨R.name a⟩

end
end RoyalCourtWOB.Codes.Ramified
