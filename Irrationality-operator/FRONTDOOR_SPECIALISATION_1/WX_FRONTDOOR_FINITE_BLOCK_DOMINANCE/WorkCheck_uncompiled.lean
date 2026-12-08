import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.«main-endpoints».Endpoint_uncompiled

/-! Prepared standalone facade work check. It uses the two explicit remaining
local obligations. No claim is made that they are inhabited. Run only on an
explicitly assigned native E worker. -/

noncomputable section
open MeasureTheory
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

#check wx06_alphabet_growth
#check wx06_grid_small
#check wx06_sz_fraction_le
#check wx06_probability_bound_of_supplications
#check wxFiniteBlockDominance_of_supplications
#check wx06_scalar_bad_null_of_supplications

example (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (hPoly : WX06BlockPolynomial P ν) (hResample : WX06BlockResampling P ν) :
    WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE P ν :=
  wxFiniteBlockDominance_of_supplications P ν hPoly hResample

end NumberTheory.FrontdoorSpecialisation1
