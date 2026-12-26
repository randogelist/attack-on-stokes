import RHRedPrimeRoot.RRProfile.BX26.Spine.Arithmetic
import RHRedPrimeRoot.FullDirichlet.main

/-! BX26. The analytic estimates remain visible in the exported types.
The separate radial route does not use the LCM inequality to obtain RH. -/
set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

/-- Only the analytic upper bound and the eventual converse are inputs. -/
theorem four_iff_rh (hu : _root_.RiemannHypothesis → CenteredUpper)
    (hl : EventuallyOddFour → _root_.RiemannHypothesis) :
    IntegerTest 4 ↔ _root_.RiemannHypothesis :=
  ⟨fun h => hl (four_to_eventual h), fun h => centered_to_four (hu h)⟩

theorem four_iff_full (hu : _root_.RiemannHypothesis → CenteredUpper)
    (hl : EventuallyOddFour → _root_.RiemannHypothesis) :
    IntegerTest 4 ↔ DirichletLZerosOnLine :=
  (four_iff_rh hu hl).trans RHRedPrimeRoot.FullDirichlet.RH_iff_full


/-- The project has a separate radial proof term for the right side.
This removes the converse as a premise, without proving CenteredUpper. -/
theorem four_iff_full_from_upper
    (hu : _root_.RiemannHypothesis → CenteredUpper) :
    IntegerTest 4 ↔ DirichletLZerosOnLine :=
  four_iff_full hu (fun _ => RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound)

/-- Exact upper-bound reduction with a matching classification of every base. -/
theorem bx26 (hu : _root_.RiemannHypothesis → CenteredUpper) (b : ℕ) :
    IntegerTest b ↔ 4 ≤ b ∧ DirichletLZerosOnLine := by
  have hr := RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound
  exact ⟨fun h => ⟨base_minimal b h, RHRedPrimeRoot.FullDirichlet.RH_to_full hr⟩,
    fun h => (base_classification (hu hr) b).mpr h.1⟩

#print axioms lcm_divides_iff
#print axioms V_prod
#print axioms base_minimal
#print axioms centered_to_four
#print axioms four_iff_rh
#print axioms four_iff_full
#print axioms four_iff_full_from_upper
#print axioms bx26

end RHRedPrimeRoot.RRProfile.BX26
