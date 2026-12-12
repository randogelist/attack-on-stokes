import KTheta6N.Spine.Small
import KTheta6N.Spine.PrimeSum

/-!
Exact connection between the Stage 2 small-prime window and the small band
of the frozen normalizer's full prime sum. The analytic prime-mass bound
remains an explicit hypothesis. Source candidate: no local Lean run.
-/

namespace KTheta.CustomSmallPrimeBridge

open Filter
open scoped BigOperators

noncomputable section

/-- Filtering the full support at the small cut gives precisely the Stage 2
prime window; this equality holds even before the frozen threshold. -/
theorem small_filter_eq_window (n : ℕ) :
    (CustomPrimeSum.primeSupport n).filter (fun p : ℕ => 108*p ≤ n) =
      Stage2.SmallCore.primeWindow n := by
  ext p
  simp only [CustomPrimeSum.primeSupport, Stage2.SmallCore.primeWindow,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hp⟩, hcut⟩
    exact ⟨by omega, hp, hcut⟩
  · rintro ⟨_, hp, hcut⟩
    exact ⟨⟨by omega, hp⟩, hcut⟩

/-- Both modules sum the same exact signed profile term over the same
prime window; no asymptotic approximation is involved. -/
theorem small_eq_frozenSmallDepth (n : ℕ) :
    CustomPrimeSum.small n = CustomSmall.frozenSmallDepth n := by
  unfold CustomPrimeSum.small CustomPrimeSum.smallTerm CustomSmall.frozenSmallDepth
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, small_filter_eq_window]
  rfl

/-- The full normalizer's small-band rate from the displayed prime-mass
premise. A separate PNT theorem is needed to supply that premise. -/
theorem smallRate_of_primeMass
    (hprimeMass : Stage2.SmallCore.PrimeMassUpper) :
    RateLower CustomPrimeSum.small (-(1/3 : ℝ)) := by
  intro ε hε
  filter_upwards [CustomSmall.frozenSmallDepth_rate_of_primeMass hprimeMass ε hε]
    with n hn
  rw [small_eq_frozenSmallDepth]
  exact hn

end
end KTheta.CustomSmallPrimeBridge
