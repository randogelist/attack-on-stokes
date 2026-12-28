import RoyalCourtWOB.Spine.Vocabulary

/-! Recover the base by projecting its row relation. The restricted
order is built from the comparison, and the layer catalog from the
records of the eventually-zero inputs. -/
namespace RoyalCourtWOB.Codes.Ramified

set_option autoImplicit false
noncomputable section

universe u v w

theorem ordered_pair_mem {E : Atoms} {x y : Z} (hx : model E x) (hy : model E y) :
    model E (ZFSet.pair x y) := by
  have h : model E ({x} : Z) := by
    have hh := pair_in_model hx hx
    rw [ZFSet.pair_eq_singleton] at hh
    exact hh
  exact pair_in_model h (pair_in_model hx hy)

namespace Data

variable (D : Data)

theorem restricted_order (B : Family) (hb : D.universeClass (familyCode B)) :
    D.universeClass (orderCode B D.compareOld) := by
  have he : Inside (model D.lang) [familyCode B] := inside_cons.mpr ⟨hb,by simp [Inside]⟩
  apply bounded_set _ (.extra 3) he
  · intro z hz
    unfold orderCode at hz
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    exact ordered_pair_mem (real_in_model D.lang p.val.1) (real_in_model D.lang p.val.2)
  · intro z _
    change z ∈ orderCode B D.compareOld ↔ restrictionTest D.compareOld z (familyCode B)
    constructor
    · intro hz
      unfold orderCode at hz
      obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
      exact ⟨p.val.1,p.val.2,(member_real _ _).mpr p.property.1,
        (member_real _ _).mpr p.property.2.1,p.property.2.2,rfl⟩
    · rintro ⟨s,t,hs,ht,hr,rfl⟩
      exact mem_order.mpr ⟨s,t,(member_real _ _).mp hs,(member_real _ _).mp ht,hr,rfl,rfl⟩

theorem range_internal {old : Family} (T : OldIndex old → Set ℕ)
    (rows : D.rows = GroundRows.rowGraph T) :
    D.universeClass (familyCode (levelBase T)) := by
  have he : Inside (model D.lang) [familyCode D.rows] :=
    inside_cons.mpr ⟨D.rows_mem,by simp [Inside]⟩
  apply bounded_set _ (.ex (.both (.mem 0 2) (.extra 2))) he (family_inside D.lang _)
  intro x _
  change x ∈ familyCode (levelBase T) ↔
    ∃ w, model D.lang w ∧ w ∈ familyCode D.rows ∧ tailRow w x
  rw [rows]
  constructor
  · intro hx
    obtain ⟨s,⟨i,hi⟩,rfl⟩ := mem_familyCode.mp hx
    subst s
    exact ⟨_,real_in_model D.lang (pairRows i.real (T i)),
      (member_real _ _).mpr ⟨i,rfl⟩,i.real,T i,rfl,rfl⟩
  · rintro ⟨w,_,hw,j,s,heq,rfl⟩
    subst w
    obtain ⟨i,hi⟩ := (member_real _ _).mp hw
    exact (member_real _ _).mpr ⟨i,(pairRows_inj hi).2⟩

end Data

variable {old : Family} [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} {ι : Type u} [LinearOrder ι]

def fixedData (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (books : Vertex → TreeBook ι) : Data where
  rows := GroundRows.rowGraph (R.agenda.levels P old (oldOrder old))
  compareOld := oldOrder old
  records := seedCatalog books

variable {R : RequestCodes old Q N} {P : DigitOrder Q N} {G : DigitInterpretation P}
    {L : InitialListings (OldIndex old)} (books : Vertex → TreeBook ι)

theorem internal_agenda (d : GroundRules R P G L) :
    AgendaModel (fixedData R P books).universeClass R.agenda P old (oldOrder old) G L := by
  let D := fixedData R P books
  have hb := D.range_internal (R.agenda.levels P old (oldOrder old)) rfl
  exact d.agendaModel hb (D.restricted_order _ hb)

theorem internal_layers (R : RequestCodes old Q N) (P : DigitOrder Q N) :
    (fixedData R P books).universeClass (familyCode (layerCatalog books)) := by
  let D := fixedData R P books
  exact class_layers_of_seeds books D.fragment.projection D.complements D.records_mem

theorem internal_filter (R : RequestCodes old Q N) (P : DigitOrder Q N) :
    (fixedData R P books).universeClass (familyCode (edgeFilter (bookGraph books))) :=
  class_edgeFilter books (fixedData R P books).fragment.projection (internal_layers books R P)

end
end RoyalCourtWOB.Codes.Ramified
