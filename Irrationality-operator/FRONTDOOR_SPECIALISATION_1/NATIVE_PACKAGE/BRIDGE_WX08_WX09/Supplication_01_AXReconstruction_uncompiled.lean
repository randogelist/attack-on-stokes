import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_AX_PRIME_FAMILY_IDENTIFICATION_uncompiled

/-! All-nine endpoint receiver with optional exact-type AX transport.
WX03 is derived internally from WX02; WX09 adds the AX identification.
The extra identification does not substitute for covariance rank. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace NumberTheory.FrontdoorSpecialisation1

open LanglandsAssembly

structure AllWXInputs where
  core : WXInputs
  actualPrimeStatistic : PrimeIndex core.primes → ℕ → TestFunction → ℝ
  actualDeterminant : PrimeIndex core.primes → ℂ → ℂ
  WX09 : WX_AX_PRIME_FAMILY_IDENTIFICATION core.primes core.WX04.measure
    actualPrimeStatistic actualDeterminant

/-- All nine endpoint inputs, with an additional primewise reconstruction
conclusion obtained from the supplied, identified AHVRPNT family. -/
theorem FRONTDOOR_T3_WITH_AX_IDENTIFICATION (W : AllWXInputs) :
    T3Target W.core.primes W.core.WX04.measure ∧
    (∀ p, (W.WX09.hvr p).sigma = W.core.WX04.measure p) ∧
    (∀ p, (W.WX09.ahvr p).spectralMeasure = W.core.WX04.measure p) ∧
    (∀ p, (W.WX09.ahvr p).determinant = W.actualDeterminant p) ∧
    ∀ p (f : TestFunction),
      Tendsto (fun X => W.actualPrimeStatistic p X f) atTop
        (nhds (∫ t : ℝ, f t ∂(W.core.WX04.measure p))) := by
  refine ⟨FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE W.core,
    W.WX09.hvr_measure_eq, W.WX09.ahvr_measure_eq,
    W.WX09.ahvr_determinant_eq, ?_⟩
  intro p f
  simpa only [W.WX09.primeStatistic_eq p, W.WX09.zeroStatistic_eq p f] using
    (W.WX09.pnt p).reconstruction f

end NumberTheory.FrontdoorSpecialisation1
