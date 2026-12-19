import OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.Spine.Field
import OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.Spine.Coincidences

/-!
# ZETA_FRONTIER_ODD_SPECIALISATION

For any infinite set A of indices, equality in ShiftGerm A is equality
at all but finitely many indices of A. The variable of ℂ(T) acts by r.
The samples of the order-zero coordinates at s = 2r + 3 are the sequences
r ↦ ζ(2(r+k)+3), with k ranging over the natural numbers.

The proof uses the eventual nonvanishing estimate behind ZETA_FRONTIER.
A general statement of functional independence alone would not ensure
independence on the odd ray. No assertion here requires independence of
the numerical constants at a single fixed index.
-/

noncomputable section

namespace Secondgen.Admission

open Cardinal OZDIAsym OZDIAsym.OddSpecialisation

/-- All translated odd-zeta sequences on every infinite set of indices.
The generated field uses only the order-zero coordinates. -/
theorem ZETA_FRONTIER_ODD_SPECIALISATION {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun k : ℕ => toShiftGerm A (fun r => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ))) ∧
    IsDomain (generated A) ∧
    Algebra.trdeg (RatFunc ℂ) (generatedField A) = ℵ₀ :=
  ⟨OddSpecialisation.independent hA, generated_domain hA, OddSpecialisation.trdeg hA⟩

/-- In particular, each individual shifted sequence is transcendental over ℂ(T). -/
theorem ZETA_FRONTIER_ODD_TRANSCENDENTAL {A : Set ℕ} (hA : A.Infinite) (k : ℕ) :
    Transcendental (RatFunc ℂ)
      (toShiftGerm A (fun r => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ))) :=
  (ZETA_FRONTIER_ODD_SPECIALISATION hA).1.transcendental k

/-- At points where R is defined it can agree with ζ(2r+3) only finitely often. -/
theorem ZETA_FRONTIER_ODD_FINITE_COINCIDENCES (R : RatFunc ℂ) :
    {r : ℕ | R.denom.eval (r : ℂ) ≠ 0 ∧ riemannZeta ((2 * r + 3 : ℕ) : ℂ) =
      RatFunc.eval (RingHom.id ℂ) (r : ℂ) R}.Finite :=
  finite_quotient R.num R.denom R.denom_ne_zero

#print axioms OddSpecialisation.rationalMap_X
#print axioms OddSpecialisation.odd_on_ray
#print axioms OddSpecialisation.jets_independent
#print axioms ZETA_FRONTIER_ODD_SPECIALISATION
#print axioms ZETA_FRONTIER_ODD_TRANSCENDENTAL
#print axioms ZETA_FRONTIER_ODD_FINITE_COINCIDENCES

end Secondgen.Admission

end
