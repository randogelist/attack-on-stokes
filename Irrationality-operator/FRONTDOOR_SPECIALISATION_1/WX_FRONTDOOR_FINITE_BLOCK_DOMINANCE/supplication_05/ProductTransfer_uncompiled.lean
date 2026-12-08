import FRONTDOOR_SPECIALISATION_1.WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE.supplication_04.FiniteGridBound_uncompiled
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! WX06 supplication_05: exact product-resampling identity and the
derived probability estimate. The identity, still a proof obligation,
has no reference to a polynomial degree, a rank bound or scalar nullity.
Prepared source; native verification pending. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NumberTheory.FrontdoorSpecialisation1
open NumberTheory.Frontdoor

/-- The remaining measure-theoretic obligation: measurable scalar event
and exact uniform finite-block averaging. Prove from codeLaw itself,
arbitrary-block/complement factorization and the literal block readout.
The rank witness is deliberately not an input of this identity. -/
def WX06BlockResampling (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ) : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (s : ℝ), 0 < s → s < 1 →
    ∀ (T : ScalarTest P) (J : Fin T.1 → ℕ), Function.Injective J →
      MeasurableSet (scalarBad P ν b s T) ∧
      codeLaw b hb s (scalarBad P ν b s T) =
        ∫⁻ c, wx06ConditionalBadFraction P ν b s c T J ∂(codeLaw b hb s)

/-- The quantitative global field is assembled from the independent local
polynomial and product-resampling obligations, not taken as an input. -/
theorem wx06_probability_bound_of_supplications
    (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (hPoly : WX06BlockPolynomial P ν) (hResample : WX06BlockResampling P ν)
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (T : ScalarTest P) (n : ℕ) (J : Fin T.1 → ℕ)
    (hJ : RankBlock P ν b hb s T.2.1.1 T.2.2.1.1 n J)
    (m : ℕ) (hm : 0 < m) (hM : ∀ i, m ≤ alphabet b s (J i)) :
    codeLaw b hb s (scalarBad P ν b s T) ≤ gridBound P T m := by
  have hpoint : ∀ᵐ c ∂(codeLaw b hb s),
      wx06ConditionalBadFraction P ν b s c T J ≤ gridBound P T m := by
    filter_upwards [hPoly b hb s hs ht T n J hJ] with c hc
    obtain ⟨R, hR, hD, hread⟩ := hc
    exact wx06_conditional_fraction_le P ν b s c T J m hm hM R hR hD hread
  rw [(hResample b hb s hs ht T J hJ.1).2]
  calc
    (∫⁻ c, wx06ConditionalBadFraction P ν b s c T J ∂(codeLaw b hb s))
        ≤ ∫⁻ _ : DigitCode b s, gridBound P T m ∂(codeLaw b hb s) :=
          lintegral_mono_ae hpoint
    _ = gridBound P T m := by rw [lintegral_const, measure_univ, mul_one]

end NumberTheory.FrontdoorSpecialisation1
