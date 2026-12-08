import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.Input_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_01.AlphabetGrowth_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_02.GridSmall_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_03.BlockPolynomial_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_04.FiniteGridBound_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_05.ProductTransfer_uncompiled

/-! WX06 public assembly facade. The original WX06 contract and parent
receiver are unchanged. Exactly two local obligations remain explicit:
WX06BlockPolynomial and WX06BlockResampling. The global WX06 record
is constructed rather than assumed. Prepared source, not Lean-verified. -/

noncomputable section
open MeasureTheory
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

theorem wxFiniteBlockDominance_of_supplications
    (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (hPoly : WX06BlockPolynomial P ν) (hResample : WX06BlockResampling P ν) :
    WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE P ν where
  alphabet_growth := wx06_alphabet_growth
  grid_small := wx06_grid_small P
  probability_bound := wx06_probability_bound_of_supplications P ν hPoly hResample

/-- Public downstream readout on the same measure family and actual code law.
WX05 supplies RankBlock; it is not needed to construct the WX06 receiver. -/
theorem wx06_scalar_bad_null_of_supplications
    (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (hPoly : WX06BlockPolynomial P ν) (hResample : WX06BlockResampling P ν)
    (W5 : WX_PRIME_COVARIANCE_MOMENT_RANK P ν)
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (T : ScalarTest P) : codeLaw b hb s (scalarBad P ν b s T) = 0 :=
  scalar_bad_null P ν W5
    (wxFiniteBlockDominance_of_supplications P ν hPoly hResample)
    b hb s hs ht T

end NumberTheory.FrontdoorSpecialisation1
