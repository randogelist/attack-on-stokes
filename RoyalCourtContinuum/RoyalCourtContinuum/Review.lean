import RoyalCourtContinuum.main

/-! Native review target for the arbitrary-cardinal package. -/
set_option autoImplicit false
open RoyalCourtContinuum
open scoped Cardinal
universe u

section
variable (α : Type u) [Infinite α]

example : ∃ x : Court α, #(Set.Iic x) = (2 : Cardinal.{u}) ^ #α :=
  (ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY α).1

example (x : Court α) : #(Set.Iic x) ≤ (2 : Cardinal.{u}) ^ #α :=
  (ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY α).2
    (show #(Set.Iic x) ∈ coneSizes (Court α) from ⟨x,rfl⟩)

example (B : Set (Court α)) (h : #B ≤ (2 : Cardinal.{u}) ^ #α) : BddAbove B :=
  (ROYAL_COURT_BOUNDED_IFF B).mpr h

example (B : Set (Court α)) (h : (2 : Cardinal.{u}) ^ #α < #B) : ¬ BddAbove B :=
  fun hb => (not_le_of_gt h) ((ROYAL_COURT_BOUNDED_IFF B).mp hb)

example : Nonempty ((Order.succ ((2 : Cardinal.{u}) ^ #α)).ord.ToType ↪o Court α) :=
  (ROYAL_COURT_CHAIN_SPECTRUM α _).mpr le_rfl

example : ¬ Nonempty (((Order.succ ((2 : Cardinal.{u}) ^ #α)).ord + 1).ToType ↪o Court α) :=
  fun h => (not_le_of_gt (Order.lt_succ _)) ((ROYAL_COURT_SUCCESSOR_CHAIN_IFF α (Order.succ ((2 : Cardinal.{u}) ^ #α))).mp h)

example (μ : Cardinal.{u}) (h : μ ≤ (2 : Cardinal.{u}) ^ #α) :
    Nonempty ((μ.ord + 1).ToType ↪o Court α) :=
  (ROYAL_COURT_SUCCESSOR_CHAIN_IFF α μ).mpr h

example {β : Type u} (e : α ↪ β) :
    ∃ x : Court α, #(Set.Iic (coordinateEmbedding e x)) = (2 : Cardinal.{u}) ^ #α :=
  (ROYAL_COURT_RECOVERY_INSIDE e).1

example (c d : Color α) (h : colorClass c = colorClass d) :
    ∃ e : α ≃ α, ColorPull c e d :=
  (ROYAL_COURT_PERMUTATION_IFF c d).mp h
end

example (κ : Cardinal.{u}) (h : Cardinal.aleph0 ≤ κ) :
    recoveredContinuum ⟨κ,h⟩ = (2 : Cardinal.{u}) ^ κ := by
  rw [ROYAL_COURT_CONTINUUM_FUNCTION_EQ]

/- A singular cardinal of countable cofinality. -/
example : IsGreatest (coneSizes (Court (Cardinal.aleph (Ordinal.omega0.{0})).out))
    ((2 : Cardinal.{0}) ^ Cardinal.aleph (Ordinal.omega0.{0})) :=
  ROYAL_COURT_RECOVERY_AT _ (Cardinal.aleph0_le_aleph _)

example : IsGreatest (coneSizes (Court ℕ)) ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  have h := ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY ℕ
  rw [Cardinal.mk_nat] at h
  exact h

/- This tests the whole countable Court. It does not import a history theorem. -/
example : (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 1 ↔
    ¬ Nonempty ((Ordinal.omega.{0} 2 + 1).ToType ↪o Court ℕ) := by
  have h := ROYAL_COURT_GCH_AT ℕ
  have he : (Order.succ (Cardinal.aleph.{0} 1)).ord = Ordinal.omega 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two, Cardinal.ord_aleph]
  rw [Cardinal.mk_nat, Cardinal.succ_aleph0, he] at h
  exact h

#print RoyalCourtContinuum.Color
#print RoyalCourtContinuum.ColorPull
#print RoyalCourtContinuum.colorSetoid
#print RoyalCourtContinuum.courtLE
#print RoyalCourtContinuum.coneSizes
#print RoyalCourtContinuum.recoveredContinuum

#check RoyalCourtContinuum.ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY
#check RoyalCourtContinuum.ROYAL_COURT_CONTINUUM_FUNCTION_EQ
#check RoyalCourtContinuum.ROYAL_COURT_RECOVERY_AT
#check RoyalCourtContinuum.ROYAL_COURT_CHAIN_RECOVERY
#check RoyalCourtContinuum.ROYAL_COURT_SUCCESSOR_CHAIN_IFF
#check RoyalCourtContinuum.ROYAL_COURT_GCH_AT
#check RoyalCourtContinuum.ROYAL_COURT_GCH

#print axioms RoyalCourtContinuum.ROYAL_COURT_ULTRAFILTER_CLASSIFICATION
#print axioms RoyalCourtContinuum.fixed_ae
#print axioms RoyalCourtContinuum.ROYAL_COURT_PERMUTATION_IFF
#print axioms RoyalCourtContinuum.independent_coordinates
#print axioms RoyalCourtContinuum.ROYAL_COURT_SIMULTANEOUS_PROJECTIONS
#print axioms RoyalCourtContinuum.point_card
#print axioms RoyalCourtContinuum.ROYAL_COURT_CARDINALITY
#print axioms RoyalCourtContinuum.ROYAL_COURT_COFINALITY
#print axioms RoyalCourtContinuum.ROYAL_COURT_BOUNDED_IFF
#print axioms RoyalCourtContinuum.ROYAL_COURT_LEAST_UNBOUNDED
#print axioms RoyalCourtContinuum.ROYAL_COURT_CHAIN_SPECTRUM
#print axioms RoyalCourtContinuum.ROYAL_COURT_SUCCESSOR_CHAIN_IFF
#print axioms RoyalCourtContinuum.ROYAL_COURT_DOUBLE_SUCCESSOR_CHAIN
#print axioms RoyalCourtContinuum.ROYAL_COURT_GCH_AT
#print axioms RoyalCourtContinuum.ROYAL_COURT_GCH
#print axioms RoyalCourtContinuum.ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY
#print axioms RoyalCourtContinuum.ROYAL_COURT_RECOVERY_AT
#print axioms RoyalCourtContinuum.ROYAL_COURT_CONTINUUM_FUNCTION_EQ
#print axioms RoyalCourtContinuum.ROYAL_COURT_CHAIN_RECOVERY
#print axioms RoyalCourtContinuum.ROYAL_COURT_EMBEDDING_BOUND
#print axioms RoyalCourtContinuum.ROYAL_COURT_ISOMORPHISM_INVARIANT
#print axioms RoyalCourtContinuum.coordinateEmbedding_independent
#print axioms RoyalCourtContinuum.coordinateEmbedding_trans
#print axioms RoyalCourtContinuum.coordinateEmbedding_range
#print axioms RoyalCourtContinuum.coordinateEmbedding_lower
#print axioms RoyalCourtContinuum.coordinateEmbedding_cone
#print axioms RoyalCourtContinuum.ROYAL_COURT_RECOVERY_INSIDE
