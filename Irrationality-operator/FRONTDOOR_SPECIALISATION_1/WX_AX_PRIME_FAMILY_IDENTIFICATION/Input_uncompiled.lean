import FRONTDOOR_SPECIALISATION_1.Main_uncompiled
import LanglandsAssembly.NativeEndpoints

/-!
WX09: optional identification with the actual registered endpoint TYPES.
No existing principal endpoint is silently lifted to a prime-indexed family.
The arithmetic-statistic and determinant readouts must be supplied
independently and aligned with the selected prime-local construction.
The HVR kernel convention here is an explicit identification hypothesis.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NumberTheory.FrontdoorSpecialisation1

open LanglandsAssembly

structure WX_AX_PRIME_FAMILY_IDENTIFICATION (P : PrimeFamily)
    (ν : PrimeIndex P → Measure ℝ)
    (actualPrimeStatistic : PrimeIndex P → ℕ → TestFunction → ℝ)
    (actualDeterminant : PrimeIndex P → ℂ → ℂ) where
  hvr : PrimeIndex P → HVRPositiveResolvent
  ahvr : PrimeIndex P → PrincipalAHVR
  pnt : PrimeIndex P → PrincipalAHVRPNT
  hvr_measure_eq : ∀ p, (hvr p).sigma = ν p
  hvr_moment_eq : ∀ p n,
    (hvr p).actualNormalizedMoment n = ∫ t : ℝ, t^n ∂(ν p)
  hvr_resolvent_eq : ∀ p (z : ℂ), ‖z‖ < 1 →
    (hvr p).resolvent z = ∫ t : ℝ, (1-z*(t : ℂ))⁻¹ ∂(ν p)
  ahvr_measure_eq : ∀ p, (ahvr p).spectralMeasure = ν p
  ahvr_determinant_eq : ∀ p, (ahvr p).determinant = actualDeterminant p
  primeStatistic_eq : ∀ p, (pnt p).primeStatistic = actualPrimeStatistic p
  zeroStatistic_eq : ∀ p (f : TestFunction),
    (pnt p).zeroStatistic f = ∫ t : ℝ, f t ∂(ν p)

end NumberTheory.FrontdoorSpecialisation1
