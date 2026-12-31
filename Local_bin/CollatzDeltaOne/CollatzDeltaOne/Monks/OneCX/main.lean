import CollatzDeltaOne.Monks.OneCX.Spine.Discharge

/-! Full ordinary Collatz from the unchanged exceptional-difference
condition defined in CollatzDeltaOne.Monks.Spine.Statement. -/
namespace CollatzDeltaOne.Monks.OneCX

set_option autoImplicit false

theorem progression (ha : CX_arith) : Progression :=
  CollatzDeltaOne.Monks.progression positive_density ha

theorem main (ha : CX_arith) : CollatzDensity.OrdinaryCollatz :=
  CollatzDeltaOne.Monks.main positive_density ha

theorem ordinary (ha : CX_arith) :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ, CollatzDensity.ordinaryOrbit t n = 1 :=
  CollatzDeltaOne.Monks.OneCX.main ha

theorem shortcut (ha : CX_arith) : CollatzAP.Collatz :=
  CollatzDensity.collatz_iff_ordinary.mpr (CollatzDeltaOne.Monks.OneCX.main ha)

theorem wx01 (ha : CX_arith) : GapWitnesses :=
  gaps_of_progression (CollatzDeltaOne.Monks.OneCX.progression ha)

/-- Both directions are now free of density assumptions. -/
theorem arith_iff_collatz : CX_arith ↔ CollatzDensity.OrdinaryCollatz :=
  ⟨CollatzDeltaOne.Monks.OneCX.main, CollatzDeltaOne.Monks.arith_of_collatz⟩

theorem arith_iff_progression : CX_arith ↔ Progression :=
  CollatzDeltaOne.Monks.OneCX.arith_iff_collatz.trans
    CollatzDeltaOne.Monks.progression_iff.symm

end CollatzDeltaOne.Monks.OneCX

#print axioms CollatzDeltaOne.Positive.Trimmed.main
#print axioms CollatzDeltaOne.Monks.OneCX.positive_density
#print axioms CollatzDeltaOne.Monks.OneCX.dense_indices
#print axioms CollatzDeltaOne.Monks.OneCX.main
#print axioms CollatzDeltaOne.Monks.OneCX.ordinary
#print axioms CollatzDeltaOne.Monks.OneCX.arith_iff_collatz
#print axioms CollatzDeltaOne.Monks.OneCX.arith_iff_progression
