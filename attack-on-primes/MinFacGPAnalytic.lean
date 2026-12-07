import MinFacGPGibbs
import MinFacGPKernel

/-!
# Universal analytic GP package for `Nat.minFac`

This file assembles only the parameter-free analytical layers:

1. the divisor spectrum and its least ground state;
2. the positive-semidefinite exponential covariance kernel;
3. normalized-variance and free-energy recovery;
4. Gibbs-mean and logarithmic-slope recovery.

It contains no chosen integer, prime-record specialization, progression scan,
or computational-compression assertion.
-/

set_option autoImplicit false
noncomputable section

namespace MinFacGP
namespace Analytic

/-- Complete analytical package attached to one integer. -/
def FullAnalyticMinFacEncoding (N : ℕ) : Prop :=
  IsCovarianceKernel (kernel N) ∧
    AnalyticMinFacEncoding N ∧
      GibbsMinFacEncoding N

/-- Universal capstone: every integer above one admits all four analytical
coordinates of the divisor GP. -/
theorem FULL_ANALYTIC_MINFAC_ENCODING {N : ℕ} (hN : 1 < N) :
    FullAnalyticMinFacEncoding N :=
  ⟨DIVISOR_GP_COVARIANCE_KERNEL N,
    ANALYTIC_MINFAC_ENCODING hN,
    GIBBS_MINFAC_ENCODING hN⟩

/-- Expanded capstone interface for consumers that do not want the bundled
predicate. -/
theorem FULL_ANALYTIC_MINFAC_ENCODING_EXPANDED {N : ℕ} (hN : 1 < N) :
    IsCovarianceKernel (kernel N) ∧
      FreeEnergyRecoversMinFac N ∧
      NormalizedVarianceRecoversMinFac N ∧
      GibbsMeanRecoversMinFac N ∧
      LogarithmicSlopeRecoversMinFac N := by
  exact ⟨DIVISOR_GP_COVARIANCE_KERNEL N,
    freeEnergy_tendsto_minFac hN,
    normalizedVariance_tendsto_one hN,
    gibbsMean_tendsto_minFac hN,
    logarithmicSlope_tendsto_minFac hN⟩

end Analytic
end MinFacGP
