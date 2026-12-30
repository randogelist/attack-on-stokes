import FrontierArchive.LayerGeometry.Dagger.Closure

/-!
# Frontier A -> Collatz under Mazur predecessor density

This is the publication-facing theorem surface.

There are exactly two mathematical inputs:

* `MazurPredecessorDensity`: positive lower natural density of the predecessor
  set of every positive target not divisible by 3;
* `FrontierA`: cofinal zero density of the simultaneous current square-root
  restart layers over every fixed finite family of failure roots.

Everything between those two inputs and ordinary Collatz is derived in the
`Dagger` modules from the actual Collatz map.
-/

namespace CollatzFrontierA

abbrev Collatz : Prop := JointCollatz.Collatz
abbrev MazurPredecessorDensity : Prop := CollatzDagger.MazurInput
abbrev MazurPredecessorDensityNat : Prop := CollatzDagger.MazurNatInput
abbrev FrontierA : Prop := CollatzDagger.DaggerLayerInput
abbrev FrontierANat : Prop := CollatzDagger.DaggerLayerNatInput

/-- Frontier A in its real-density form and reciprocal-integer form are equivalent. -/
theorem FRONTIER_A_IFF_NAT : FrontierA ↔ FrontierANat :=
  CollatzDagger.daggerLayerInput_iff_nat

/-- Mazur's lower-density statement in the two equivalent forms used by the proof. -/
theorem MAZUR_INPUT_IFF_NAT :
    MazurPredecessorDensity ↔ MazurPredecessorDensityNat :=
  CollatzDagger.mazurInput_iff_nat

/-- A bad orbit contains a bad target to which Mazur's `3 ∤ c` theorem applies. -/
theorem BAD_HAS_MAZUR_ELIGIBLE_TARGET {n : ℕ}
    (hn : CollatzDagger.Bad n) :
    ∃ c : ℕ, CollatzDagger.Bad c ∧ c % 3 ≠ 0 :=
  CollatzDagger.exists_bad_eligible hn

/-- Every predecessor of a bad target is covered by the simultaneous current
restart layer plus the explicit lower-depth error. -/
theorem PREDECESSOR_COUNT_FRONTIER_COVER {c X : ℕ}
    (hc : CollatzDagger.Bad c) (hX : c * c ≤ X) :
    CollatzDagger.predCount c X ≤
      CollatzDagger.layerMass (c * c) X +
      CollatzDagger.layerError (c * c) X :=
  CollatzDagger.predecessor_count_le hc hX

/-- The discarded lower-depth contribution is unconditionally sublinear. -/
theorem LOWER_LAYERS_SUBLINEAR (R q : ℕ) (hq : 0 < q) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      q * CollatzDagger.layerError R X ≤ X :=
  CollatzDagger.layerError_small R q hq

/-- The direct theorem: Mazur predecessor density + Frontier A implies ordinary Collatz. -/
theorem MAZUR_PLUS_FRONTIER_A_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensity)
    (hFrontier : FrontierA) : Collatz :=
  CollatzDagger.DAGGER_PARTITION_MAZUR_CONDITIONAL_CLOSURE hMazur hFrontier

/-- In reciprocal-integer form the final contradiction is entirely over `Nat`. -/
theorem MAZUR_NAT_PLUS_FRONTIER_A_NAT_IMPLIES_COLLATZ
    (hMazur : MazurPredecessorDensityNat)
    (hFrontier : FrontierANat) : Collatz :=
  CollatzDagger.conditional_closure_nat hMazur hFrontier

/-- Under Mazur predecessor density, Frontier A is not merely sufficient:
it is equivalent to Collatz. -/
theorem MAZUR_FRONTIER_A_IFF_COLLATZ
    (hMazur : MazurPredecessorDensity) :
    FrontierA ↔ Collatz :=
  (CollatzDagger.COLLATZ_IFF_DAGGER_LAYER_UNDER_MAZUR hMazur).symm

end CollatzFrontierA
