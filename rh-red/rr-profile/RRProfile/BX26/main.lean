import RRProfile.BX26.Spine.Contour
import RHRedPrimeRoot.RRProfile.BX26.main

/-!
BX26. Both directions of the base-four criterion.
The proof of four_iff_rh uses no separate proof term for RH.
The last equivalence explicitly uses the project's FullDirichlet theorem.
-/
set_option autoImplicit false

namespace RRProfile.BX26

open RHRedPrimeRoot.RRProfile.BX26

theorem four_iff_rh : IntegerTest 4 ↔ _root_.RiemannHypothesis :=
  ⟨rh_of_four, four_of_rh⟩

theorem classification_iff_rh :
    (∀ b : ℕ, IntegerTest b ↔ 4 ≤ b) ↔ _root_.RiemannHypothesis :=
  ⟨fun h => rh_of_four ((h 4).mpr le_rfl),
    fun hr => bases_of_envelope (envelope_of_rh hr)⟩

theorem four_iff_full : IntegerTest 4 ↔ DirichletLZerosOnLine :=
  RRProfile.BX26.four_iff_rh.trans RHRedPrimeRoot.FullDirichlet.RH_iff_full

theorem odd_cubic_iff_full : OddCubic ↔ DirichletLZerosOnLine :=
  (odd_iff_of_envelope envelope_of_rh).trans RHRedPrimeRoot.FullDirichlet.RH_iff_full

theorem eventual_iff_four : EventuallyOddFour ↔ IntegerTest 4 :=
  ⟨fun h => four_of_rh (rh_of_eventual h), four_to_eventual⟩

theorem odd_J_iff_full : OddJ ↔ DirichletLZerosOnLine :=
  odd_J_iff.trans odd_cubic_iff_full

theorem J_iff_full :
    (∀ j : ℕ, 2 ≤ j → J j < 2 * j^3) ↔ DirichletLZerosOnLine :=
  J_four_iff.trans RRProfile.BX26.four_iff_full

theorem main :
    (∀ j : ℕ, 2 ≤ j → V (2 * j ^ 2) < 4 ^ (j ^ 3) * V (j ^ 2) ^ 4) ↔
      DirichletLZerosOnLine :=
  RRProfile.BX26.four_iff_full

#print axioms envelope_of_rh
#print axioms four_of_rh
#print axioms RRProfile.BX26.four_iff_rh
#print axioms classification_iff_rh
#print axioms odd_cubic_iff_full
#print axioms eventual_iff_four
#print axioms odd_J_iff_full
#print axioms J_iff_full
#print axioms main

end RRProfile.BX26
