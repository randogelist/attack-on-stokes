import SCBConservation.Link.Spine.Physical

/-!
CH elimination and the native stopped commutator bound.
The optional complexity corollary has its own import in Link.Joint.
-/
set_option autoImplicit false
namespace SCBConservation.Link

/-- A proof of S in ZFC + CH and an interpretation of its finite tests
yield a ZFC proof of S and a physical obstruction in the same argument. -/
theorem main (P : Presentation) (C : Scheme)
    (L : Unconditional.ConstructibleCase) (sound : CompactSound P.D C)
    (h : Proves ZFC_CH P.S) :
    Proves ZFC P.S ∧ SCBGoal01.SCB ∧ ¬ SCBGoal01.NSE_global :=
  from_translation P C
    (Unconditional.for_test (Unconditional.of_constructible_case L) P.D).mp sound h

/-- If global regularity holds, neither theory can prove this particular
soundly interpreted S. This makes no assertion that either proves its negation. -/
theorem nonprovability (P : Presentation) (C : Scheme)
    (L : Unconditional.ConstructibleCase) (sound : CompactSound P.D C)
    (g : SCBGoal01.NSE_global) : ¬ Proves ZFC_CH P.S ∧ ¬ Proves ZFC P.S :=
  ⟨fun h => (main P C L sound h).2.2 g, fun h => (from_zfc P C sound h).2 g⟩

end SCBConservation.Link

#print axioms SCBConservation.Link.Universe.standard_truth
#print axioms SCBConservation.Link.Family.finite_iff
#print axioms SCBConservation.Link.native_iff
#print axioms SCBConservation.Link.represented_iff
#print axioms SCBConservation.Link.via_trials
#print axioms SCBConservation.Link.via_exact
#print axioms SCBConservation.Link.main
