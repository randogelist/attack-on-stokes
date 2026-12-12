import KTheta6N.Spine.KThetaTailAssembly

/-!
# Quotient-moment reduction (candidate)

This reduces the remaining tail quotient-moment premise to p-integrality of
its actual coefficients and active Bernoulli moments. Neither latter input
is proved here. The module has not been run through Lean or audited.
-/

open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.TailMomentReduction
noncomputable section

/-- A polynomial with integral coefficients has integral `polyMoment` when
the moments at its actual support indices are integral. -/
theorem polyMoment_integral_of_support (p : ℕ) [Fact p.Prime] (Q : ℚ[X])
    (hQ : Apery.GV p Q 0)
    (hM : ∀ e ∈ Q.support, Apery.VG p (Family.moment e) 0) :
    Apery.VG p (Family.polyMoment Q) 0 := by
  unfold Family.polyMoment Polynomial.sum
  apply Apery.VG.sum
  intro e he
  simpa only [zero_add] using (hQ e).mul (hM e he)

/-- Remaining concrete denominator/division condition, not assumed proved. -/
def QuotientCoefficientsIntegral : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p →
    ∀ k : ℕ, k ≤ 12*n-2 → Apery.GV p (Family.quotient n k) 0

/-- Remaining concrete Bernoulli moment condition on the active support. -/
def QuotientSupportMomentsIntegral : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p →
    ∀ k : ℕ, k ≤ 12*n-2 → ∀ e ∈ (Family.quotient n k).support,
      Apery.VG p (Family.moment e) 0

/-- The two explicit support conditions imply the single quotient premise of
`TailAssembly`; this does not establish either condition. -/
theorem quotientMoments_of_support
    (hQ : QuotientCoefficientsIntegral)
    (hM : QuotientSupportMomentsIntegral) :
    TailAssembly.QuotientMomentsIntegral := by
  filter_upwards [hQ, hM] with n hnQ hnM
  intro p hp htail k hk
  letI : Fact p.Prime := ⟨hp⟩
  exact polyMoment_integral_of_support p (Family.quotient n k)
    (hnQ p hp htail k hk) (hnM p hp htail k hk)

/-- Conditional exact tail endpoint; both mathematical premises remain
explicit in its type. -/
theorem tailCoefficients_of_support
    (hQ : QuotientCoefficientsIntegral)
    (hM : QuotientSupportMomentsIntegral) : CustomChain.TailCoefficients :=
  TailAssembly.tailCoefficients_of_quotientMoments (quotientMoments_of_support hQ hM)

end
end KTheta.TailMomentReduction
