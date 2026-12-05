import AttackOnTPC.FixedAnchorInterface
import AttackOnTPC.PrimeQuarterGap

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor

namespace AttackOnTPC.AxiomaticReceiver

/-! Minimal independent logical receiving spine for the exact shared
fixed-anchor definitions. The analytic outer limit and normalized Abel
limit are explicit premises here. Neither is asserted by this module. -/

def AnchorCutoffLimit (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ t : ℝ, Tendsto (fun M : ℕ => zeroStatistic χ (anchorTest M t))
    atTop (𝓝 (criticalAnchor χ t))

def AnchorRatioLimit (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Tendsto (normalizedReadout χ (criticalAnchor χ) n) (𝓝[>] 0)
      (𝓝 (QuarterGap.ratio n))

def anchorOfCutoffLimit (χ : DirichletCharacter ℂ 1)
    (hAHVR : SharpReconstruction χ) (hCutoff : AnchorCutoffLimit χ) :
    OrderedAnchor χ where
  inner t M := zeroStatistic χ (anchorTest M t)
  value := criticalAnchor χ
  inner_limit t M := hAHVR (anchorTest M t)
  outer_limit := hCutoff

theorem anchorOfCutoffLimit_exact (χ : DirichletCharacter ℂ 1)
    (hAHVR : SharpReconstruction χ) (hCutoff : AnchorCutoffLimit χ) :
    (anchorOfCutoffLimit χ hAHVR hCutoff).value = criticalAnchor χ := rfl

theorem spectralPrime_iff_of_ratioLimit (χ : DirichletCharacter ℂ 1)
    (hRatio : AnchorRatioLimit χ) {n : ℕ} (hn : 2 ≤ n) :
    SpectralPrime χ (criticalAnchor χ) n ↔ n.Prime := by
  letI : NeBot (𝓝[>] (0 : ℝ)) :=
    nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  constructor
  · intro h
    obtain ⟨r, hr, hlim⟩ := h
    have he : r = QuarterGap.ratio n :=
      tendsto_nhds_unique hlim (hRatio n hn)
    exact (QuarterGap.prime_iff_half_lt_ratio hn).mpr (he ▸ hr)
  · intro hp
    exact ⟨QuarterGap.ratio n,
      (QuarterGap.prime_iff_half_lt_ratio hn).mp hp, hRatio n hn⟩

theorem TPC_IFF_COFINAL_SPECTRAL_PAIRS_OF_RATIO_LIMIT
    (χ : DirichletCharacter ℂ 1) (hRatio : AnchorRatioLimit χ) :
    TwinPrimeConjecture ↔ CofinalSpectralPairs χ (criticalAnchor χ) := by
  constructor
  · intro ht B
    obtain ⟨n, hn, hp, hq⟩ := ht (max B 2)
    have hn2 : 2 ≤ n := (le_max_right B 2).trans hn
    exact ⟨n, hn, (spectralPrime_iff_of_ratioLimit χ hRatio hn2).mpr hp,
      (spectralPrime_iff_of_ratioLimit χ hRatio (show 2 ≤ n + 2 by omega)).mpr hq⟩
  · intro hs B
    obtain ⟨n, hn, hp, hq⟩ := hs B
    have hn2 : 2 ≤ n := (le_max_right B 2).trans hn
    exact ⟨n, (le_max_left B 2).trans hn,
      (spectralPrime_iff_of_ratioLimit χ hRatio hn2).mp hp,
      (spectralPrime_iff_of_ratioLimit χ hRatio (show 2 ≤ n + 2 by omega)).mp hq⟩

/-- The receiving theorem certifies the ordered AHVRPNT anchor witness
as well as the actual arithmetic GP/GGH/TPC endpoint types. -/
def ReceiverConclusions (χ : DirichletCharacter ℂ 1) : Prop :=
  ∃ A : OrderedAnchor χ, A.value = criticalAnchor χ ∧
    CofinalSpectralPairs χ A.value ∧
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture

theorem AHVRPNT_HVR_GP_GGH_CONDITIONAL_RECEIVER
    (χ : DirichletCharacter ℂ 1)
    (hAHVR : SharpReconstruction χ)
    (hCutoff : AnchorCutoffLimit χ)
    (hRatio : AnchorRatioLimit χ)
    (hPair : CofinalSpectralPairs χ (criticalAnchor χ)) :
    ReceiverConclusions χ := by
  let A := anchorOfCutoffLimit χ hAHVR hCutoff
  have ht := (TPC_IFF_COFINAL_SPECTRAL_PAIRS_OF_RATIO_LIMIT χ hRatio).mpr hPair
  refine ⟨A, rfl, ?_, TPC_IFF_GP_TAIL_FLOOR.mp ht,
    TPC_IFF_GGH_TAIL_SATURATION.mp ht, ht⟩
  change CofinalSpectralPairs χ (criticalAnchor χ)
  exact hPair

theorem RECEIVER_CONCLUSIONS_TO_TPC (χ : DirichletCharacter ℂ 1)
    (h : ReceiverConclusions χ) : TwinPrimeConjecture := by
  obtain ⟨_, _, _, _, _, ht⟩ := h
  exact ht

end AttackOnTPC.AxiomaticReceiver
