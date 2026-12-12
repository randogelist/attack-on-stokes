import KTheta6N.Spine.TQuotient
import KTheta6N.Spine.TBernoulli
import KTheta6N.Spine.KTHETA_SMALL_PRIME_HANDOFF

/-!
Candidate assembly for the exact frozen tail input.  It uses the 9n
quotient-degree bound and bounded Bernoulli moment on the full k ≤ 12n
window of the audited tail bridge.  No local Lean build or audit was run.
-/

open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.TailNext.Assembly
noncomputable section

/-- Coefficientwise p-integrality and p-integrality of the moments on the
actual support imply p-integrality of the polynomial moment. -/
theorem polyMoment_integral_of_support (p : ℕ) [Fact p.Prime] (Q : ℚ[X])
    (hQ : Apery.GV p Q 0)
    (hM : ∀ e ∈ Q.support, Apery.VG p (Family.moment e) 0) :
    Apery.VG p (Family.polyMoment Q) 0 := by
  unfold Family.polyMoment Polynomial.sum
  apply Apery.VG.sum
  intro e he
  simpa only [zero_add] using (hQ e).mul (hM e he)

/-- Candidate discharge of the exact, wider polynomial-moment condition in
the previously audited tail bridge. -/
theorem quotient_moment_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (hk : k ≤ 12*n) :
    Apery.VG p (Family.polyMoment (Family.quotient n k)) 0 := by
  apply polyMoment_integral_of_support p (Family.quotient n k)
    (Quotient.quotient_gauss n k p)
  intro e he
  have hd := Quotient.quotient_degree_le n k (by omega) hk
  have hedeg : e ≤ (Family.quotient n k).natDegree := by
    by_contra hgt
    have hz : (Family.quotient n k).coeff e = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact (Polynomial.mem_support_iff.mp he) hz
  exact Bernoulli.boundedMoment n p e hn hp (by omega)

/-- Candidate exact tail coefficient theorem.  It is not A-tier until the
matching external Lean compiler and theorem-level axiom audit succeed. -/
theorem tailCoefficients : CustomChain.TailCoefficients := by
  apply Advance.Tail.tailCoefficients_of_polynomial_moments
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  intro p hp htail k hk
  letI : Fact p.Prime := ⟨hp⟩
  exact quotient_moment_integral n p k hn htail hk

/-- The inherited endpoint with the candidate tail input supplied.  The
four other mathematical inputs remain explicit, and this proof is unaudited. -/
theorem irrational_of_four_inputs
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Frontier.irrational_of_five_inputs hmiddle hhigh tailCoefficients hconfig hmiddleRate

end
end KTheta.TailNext.Assembly
