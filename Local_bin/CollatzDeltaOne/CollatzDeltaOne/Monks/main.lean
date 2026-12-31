import CollatzDeltaOne.Monks.Spine.Certificates

/-! Conditional full Collatz on ordinary positive starts.
Both hypotheses are theorem arguments. CX_arith is an open conjecture. -/

namespace CollatzDeltaOne.Monks

set_option autoImplicit false

theorem progression (hp : CX_pos) (ha : CX_arith) : Progression :=
  solve_progression (dense_of_pos hp) ha

theorem main (hp : CX_pos) (ha : CX_arith) : CollatzDensity.OrdinaryCollatz :=
  of_progression (progression hp ha)

theorem statement_proof : Statement := main

theorem ordinary (hp : CX_pos) (ha : CX_arith) :
    ∀ n : ℕ, 0 < n → ∃ t : ℕ, CollatzDensity.ordinaryOrbit t n = 1 :=
  main hp ha

theorem shortcut (hp : CX_pos) (ha : CX_arith) : CollatzAP.Collatz :=
  CollatzDensity.collatz_iff_ordinary.mpr (main hp ha)

theorem wx01 (hp : CX_pos) (ha : CX_arith) : GapWitnesses :=
  gaps_of_progression (progression hp ha)

theorem of_lower (hl : DensityCounts.PositiveLower (CollatzDensity.Predecessor 1))
    (ha : CX_arith) : CollatzDensity.OrdinaryCollatz :=
  of_progression (solve_progression (dense_of_lower hl) ha)

theorem arith_iff_collatz (hp : CX_pos) :
    CX_arith ↔ CollatzDensity.OrdinaryCollatz :=
  ⟨main hp, arith_of_collatz⟩

end CollatzDeltaOne.Monks

#print axioms CollatzDeltaOne.Monks.finite_certificate
#print axioms CollatzDeltaOne.Monks.main
#print axioms CollatzDeltaOne.Monks.wx01
#print axioms CollatzDeltaOne.Monks.arith_iff_collatz
