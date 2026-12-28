import RoyalCourtContinuum.Spine.Chains
import RoyalCourtContinuum.Spine.Support
import RoyalCourtContinuum.Spine.Symmetry

/-! Continuum function recovery. The observable uses only the ordered
set of symmetry classes. The maximum is attained even at singular κ. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal
universe u

/-- An order invariant, defined without reference to a coordinate type. -/
def coneSizes (P : Type u) [PartialOrder P] : Set Cardinal.{u} :=
  Set.range (fun x : P => #(Set.Iic x))

/-- The continuum at the cardinality of α is the greatest size of
a principal lower set of the Royal Court. -/
theorem ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY (α : Type u) [Infinite α] :
    IsGreatest (coneSizes (Court α)) ((2 : Cardinal.{u}) ^ #α) := by
  have h : (2 : Cardinal.{u}) ^ #α ≤ #(Court α) :=
    (Cardinal.cantor ((2 : Cardinal.{u}) ^ #α)).le.trans_eq (ROYAL_COURT_CARDINALITY α).symm
  obtain ⟨B,hB⟩ := Cardinal.le_mk_iff_exists_set.mp h
  obtain ⟨x,hx⟩ := (ROYAL_COURT_BOUNDED_IFF B).mpr hB.le
  have sub : B ⊆ Set.Iic x := fun _ hb => hx hb
  constructor
  · exact ⟨x,le_antisymm (cone_bound x) (hB.symm.trans_le (Cardinal.mk_le_mk_of_subset sub))⟩
  · rintro b ⟨y,rfl⟩
    exact cone_bound y

/-- Cardinal-indexed form. No regularity is assumed of κ or its power set. -/
theorem ROYAL_COURT_RECOVERY_AT (κ : Cardinal.{u}) (h : Cardinal.aleph0 ≤ κ) :
    IsGreatest (coneSizes (Court κ.out)) ((2 : Cardinal.{u}) ^ κ) := by
  letI : Infinite κ.out := Cardinal.infinite_iff.mpr (by rw [Cardinal.mk_out]; exact h)
  have q := ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY κ.out
  rw [Cardinal.mk_out] at q
  exact q

/-- The function extracted from all the Court orders, on the infinite cardinals. -/
def recoveredContinuum (κ : {κ : Cardinal.{u} // Cardinal.aleph0 ≤ κ}) : Cardinal.{u} :=
  sSup (coneSizes (Court κ.val.out))

/-- Extensional equality of functions on the entire indicated universe. -/
theorem ROYAL_COURT_CONTINUUM_FUNCTION_EQ :
    recoveredContinuum.{u} =
      (fun κ : {κ : Cardinal.{u} // Cardinal.aleph0 ≤ κ} => (2 : Cardinal.{u}) ^ κ.val) := by
  funext κ
  have h := ROYAL_COURT_RECOVERY_AT κ.val κ.property
  unfold recoveredContinuum
  exact le_antisymm (csSup_le ⟨_,h.1⟩ (fun _ hb => h.2 hb)) (le_csSup ⟨_,h.2⟩ h.1)

/-- The same maximum can be read using only tests for successor chains. -/
theorem ROYAL_COURT_CHAIN_RECOVERY (α : Type u) [Infinite α] :
    IsGreatest {μ : Cardinal.{u} | Nonempty ((μ.ord + 1).ToType ↪o Court α)}
      ((2 : Cardinal.{u}) ^ #α) := by
  constructor
  · exact (ROYAL_COURT_SUCCESSOR_CHAIN_IFF α ((2 : Cardinal.{u}) ^ #α)).mpr le_rfl
  · intro μ h
    exact (ROYAL_COURT_SUCCESSOR_CHAIN_IFF α μ).mp h

/-- The first size at which an unbounded family is possible. -/
theorem ROYAL_COURT_LEAST_UNBOUNDED (α : Type u) [Infinite α] :
    IsLeast {μ : Cardinal.{u} | ∃ B : Set (Court α), ¬ BddAbove B ∧ #B = μ}
      (Order.succ ((2 : Cardinal.{u}) ^ #α)) := by
  have h : Order.succ ((2 : Cardinal.{u}) ^ #α) ≤ #(Court α) :=
    (Order.succ_le_iff.mpr (Cardinal.cantor ((2 : Cardinal.{u}) ^ #α))).trans_eq
      (ROYAL_COURT_CARDINALITY α).symm
  obtain ⟨B,hB⟩ := Cardinal.le_mk_iff_exists_set.mp h
  constructor
  · refine ⟨B,?_,hB⟩
    rw [ROYAL_COURT_BOUNDED_IFF,hB]
    exact not_le_of_gt (Order.lt_succ _)
  · rintro μ ⟨D,hD,rfl⟩
    exact Order.succ_le_iff.mpr (lt_of_not_ge (fun h => hD ((ROYAL_COURT_BOUNDED_IFF D).mpr h)))

/-- An order comparison of Courts implies the corresponding inequality
between values of the continuum function. -/
theorem ROYAL_COURT_EMBEDDING_BOUND {α β : Type u} [Infinite α] [Infinite β]
    (e : Court α ↪o Court β) : (2 : Cardinal.{u}) ^ #α ≤ (2 : Cardinal.{u}) ^ #β := by
  obtain ⟨f⟩ := (ROYAL_COURT_SUCCESSOR_CHAIN_IFF α ((2 : Cardinal.{u}) ^ #α)).mpr le_rfl
  exact (ROYAL_COURT_SUCCESSOR_CHAIN_IFF β ((2 : Cardinal.{u}) ^ #α)).mp ⟨f.comp e⟩

theorem ROYAL_COURT_ISOMORPHISM_INVARIANT {α β : Type u} [Infinite α] [Infinite β]
    (e : Court α ≃o Court β) : (2 : Cardinal.{u}) ^ #α = (2 : Cardinal.{u}) ^ #β :=
  le_antisymm (ROYAL_COURT_EMBEDDING_BOUND e.toOrderEmbedding)
    (ROYAL_COURT_EMBEDDING_BOUND e.symm.toOrderEmbedding)

/-- One larger Court with its marked coordinate suborders recovers the
continuum function below its size. Cones are taken in the ambient order. -/
theorem ROYAL_COURT_RECOVERY_INSIDE {α β : Type u} [Infinite α] (e : α ↪ β) :
    IsGreatest (Set.range (fun x : Court α => #(Set.Iic (coordinateEmbedding e x))))
      ((2 : Cardinal.{u}) ^ #α) := by
  have he : (fun x : Court α => #(Set.Iic (coordinateEmbedding e x))) =
      (fun x : Court α => #(Set.Iic x)) := funext (coordinateEmbedding_cone e)
  rw [he]
  exact ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY α

end
end RoyalCourtContinuum
