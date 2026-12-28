import RoyalCourtHistory.Supply.Construction

/-! BX40. A simultaneous family of weak P points above small sets of types.
Taking the identity component map makes relative separation exactly the
weak P condition used in the original comparison theorem. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

open Supply

theorem BX40 : MarkerSupply := by
  intro B hB
  have liftId (V : Point) (_ : Free V) : ∃ U : Point, Holds U ∅ ∧ Push U id V :=
    ⟨V,fun _ h => (Set.notMem_empty _ h).elim,fun _ => Iff.rfl⟩
  obtain ⟨W,_,free,sep,avoid,high⟩ := construct id ∅ liftId B hB
  have weak (x : Labels) : WeakP (W x) := (weakP_iff _).mpr ⟨free x,sep x⟩
  exact ⟨⟨W,weak,avoid⟩,high⟩

theorem Supply.empty_bounds : Cardinal.mk ↥(∅ : Set Orbit) ≤ Cardinal.mk (Set ℕ) :=
  (show (∅ : Set Orbit).Countable from Set.countable_empty).le_aleph0.trans
    (Cardinal.aleph0_le_continuum.trans_eq idx_size.symm)

theorem BX40_markers : Nonempty Markers := by
  obtain ⟨m,_⟩ := BX40 ∅ empty_bounds
  exact ⟨m⟩

theorem ROYAL_COURT_SYMMETRY_CARDINAL_ZFC :
    Cardinal.mk CourtClasses = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  obtain ⟨m⟩ := BX40_markers
  exact ROYAL_COURT_SYMMETRY_CARDINAL m

/-- An arbitrary history admits a strictly inflationary order embedding
of the full order if and only if it has infinitely many realizations. -/
theorem ROYAL_COURT_HISTORY_IFF_INFINITE_ZFC (p : Set Orbit) :
    (InHistory p).Infinite ↔
      ∃ G : Orbit ↪o Orbit, ∀ x, Realizes p (G x) ∧ x < G x := by
  obtain ⟨m⟩ := BX40_markers
  exact ROYAL_COURT_HISTORY_IFF_INFINITE p (m.weak ∅)

end
end RoyalCourtHistory
