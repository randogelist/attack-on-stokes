import GoldbachConjecture.UnifiedSpectralCertificate
import LanglandsAssembly.AHVRPNTSharpCutoffClosure

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace GoldbachConjecture.AHVRSpectralReadout

open QuarterScaleArithmetic QuarterScaleReceiving UnifiedSpectralCertificate LanglandsAssembly

/-- Smooth compact log-frequency bump with value one at zero. -/
def frequencyBump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (1 - (1 - x^2)⁻¹) else 0

def modeWidth (n : ℕ) : ℝ := (4 * (n : ℝ))⁻¹

/-- At log m, for integers m,n >= 2, this is the Kronecker delta.
The on-paper frequency-isolation proof is in the B-Tier manuscript. -/
def logFrequencyBump (n : ℕ) (u : ℝ) : ℝ :=
  frequencyBump ((u - Real.log (n : ℝ)) / modeWidth n) +
  frequencyBump ((u + Real.log (n : ℝ)) / modeWidth n)

/-- Real restriction of the entire angular Fourier transform of the
even log-frequency bump. -/
def logMode (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, logFrequencyBump n u * Real.cos (t * u)

/-- Polar and archimedean terms in Guinand--Weil. The zero-frequency
log(pi) term vanishes because logFrequencyBump n 0 = 0 for n >= 2.
Evenness identifies h(i/2) with the cosh moment. -/
def logModeCorrection (n : ℕ) : ℝ :=
  2 * (∫ u : ℝ, logFrequencyBump n u * Real.cosh (u / 2)) +
    (1 / (2 * Real.pi)) *
      (∫ t : ℝ, logMode n t *
        (Complex.digamma (Complex.mk (1 / 4) (t / 2))).re)

def heightCutoff (T t : ℝ) : ℝ :=
  max 0 (min 1 (2 - |t| / T))

/-- The literal conductor-one critical-line zero statistic, evaluated on
the real compactly supported test heightCutoff(T)*logMode(n). The analytic
construction of that test and summability are part of the transfer proof.
No arbitrary spectral measure or RH assertion is inserted. -/
def criticalLineMoment (n : ℕ) (T : ℝ) : ℝ :=
  ∑' t : ℝ,
    (AHVRPNTSharpCutoff.multiplicity (1 : DirichletCharacter ℂ 1) t : ℝ) *
      (heightCutoff T t * logMode n t)

def IsProperPower (n : ℕ) : Prop :=
  ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a^k = n

/-- Prime-power suppression without using a prime-pair predicate.
Under RH the full-height version recovers the actual prime log weights. -/
def spectralPrimeReadout (T : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n < 2 ∨ IsProperPower n then 0 else
    Real.sqrt (n : ℝ) / 2 * (logModeCorrection n - criticalLineMoment n T)

def spectralHeight (κ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 + κ)

def spectralExponentialSum (κ : ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (spectralPrimeReadout (spectralHeight κ N) n : ℂ) * e ((n : ℝ) * α)

def spectralMinorContribution (κ : ℝ) (N : ℕ) : ℝ :=
  ∫ α in minorArcs N,
    (spectralExponentialSum κ N α ^ 2 * e (-(N : ℝ) * α)).re

def spectralPredictedTotal (κ : ℝ) (N : ℕ) : ℝ :=
  mainTerm N + spectralMinorContribution κ N

/-- Guinand--Weil exact isolation and the quantitative spectral-tail
transfer. For κ>0 the manuscript proves the stronger O(N^(-M)) error
for each M>0, using the zero count and the norm-one minor-arc kernel.
This is the explicit B-Tier-to-Lean analytic provider still to formalize,
not a new admitted axiom and not an assumed positive Goldbach margin. -/
def AHVRReadoutTransfer (κ : ℝ) : Prop :=
  0 < κ → PoissonLelong.PrimitiveDirichletGRH →
    QuarterScaleError predictedTotal (spectralPredictedTotal κ)

def proxySlack (U : UniversalCompletedLFamily) (F : ℕ → ℝ)
    (η c : ℝ) (N : ℕ) (z : ZeroProbe U) : ℝ :=
  F N - c * (N : ℝ)^((3 : ℝ) / 4 + η) -
    (N : ℝ) * (1 + |F N|) * zeroDefect U z

def ProxyCertificate (U : UniversalCompletedLFamily) (F : ℕ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ,
    ∀ N : ℕ, 4 ≤ N → 2 ∣ N → X ≤ N →
      ∀ z : ZeroProbe U, 0 ≤ proxySlack U F η c N z

/-- Single joint positivity construction in the finite spectral readout. -/
def GOLDBACH_AHVR_SPECTRAL_CERTIFICATE (U : UniversalCompletedLFamily)
    (κ : ℝ) : Prop :=
  ProxyCertificate U (spectralPredictedTotal κ)

theorem proxy_iff_coveredRH_and_margin
    (U : UniversalCompletedLFamily) (F : ℕ → ℝ) :
    ProxyCertificate U F ↔
      UNIVERSAL_RH_PLUS (coveredFamily U) ∧ QuarterScaleMargin F := by
  constructor
  · rintro ⟨η, hη, c, hc, X, h⟩
    constructor
    · intro L ρ hz
      by_contra hn
      let d : ℝ := (ρ.re - (1 : ℝ) / 2)^2
      have hd : 0 < d := by
        dsimp [d]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / d)
      let N : ℕ := 2 * (X + m + 4)
      have h4 : 4 ≤ N := by dsimp [N]; omega
      have he : 2 ∣ N := ⟨X + m + 4, rfl⟩
      have hNX : X ≤ N := by dsimp [N]; omega
      have hmN : m ≤ N := by dsimp [N]; omega
      have hmNr : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hNpos : 0 < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      have hbig : 1 < (N : ℝ) * d :=
        ((div_lt_iff₀ hd).mp hm).trans_le
          (mul_le_mul_of_nonneg_right hmNr hd.le)
      have hfac : 0 < 1 + |F N| := by positivity
      have hpen : 1 + |F N| <
          (N : ℝ) * (1 + |F N|) * d := by
        calc
          _ = 1 * (1 + |F N|) := by ring
          _ < ((N : ℝ) * d) * (1 + |F N|) :=
            mul_lt_mul_of_pos_right hbig hfac
          _ = _ := by ring
      have hterm : 0 < c * (N : ℝ)^((3 : ℝ) / 4 + η) :=
        mul_pos hc (Real.rpow_pos_of_pos hNpos _)
      let z : ZeroProbe U := some ⟨L, ⟨ρ, hz⟩⟩
      have hb := h N h4 he hNX z
      change 0 ≤ F N - c * (N : ℝ)^((3 : ℝ) / 4 + η) -
        (N : ℝ) * (1 + |F N|) * d at hb
      linarith [le_abs_self (F N)]
    · refine ⟨η, hη, c, hc, X, ?_⟩
      intro N h4 he hNX
      have hb := h N h4 he hNX (none : ZeroProbe U)
      simp only [proxySlack, zeroDefect, mul_zero, sub_zero] at hb
      exact sub_nonneg.mp hb
  · rintro ⟨hRH, η, hη, c, hc, X, hX⟩
    refine ⟨η, hη, c, hc, X, ?_⟩
    intro N h4 he hNX z
    have hz : zeroDefect U z = 0 := by
      cases z with
      | none => rfl
      | some z =>
        change (z.2.1.re - (1 : ℝ) / 2)^2 = 0
        rw [hRH z.1 z.2.1 z.2.2] <;> ring
    simpa only [proxySlack, hz, mul_zero, sub_zero] using
      sub_nonneg.mpr (hX N h4 he hNX)

private theorem quarterScaleError_symm {F H : ℕ → ℝ}
    (h : QuarterScaleError F H) : QuarterScaleError H F := by
  intro ε hε
  obtain ⟨C, hC, X, hX⟩ := h ε hε
  refine ⟨C, hC, X, ?_⟩
  intro N h4 he hNX
  rw [abs_sub_comm]
  exact hX N h4 he hNX

/-- First recover covered RH from the proxy itself. Only then invoke the
conditional analytic transfer. Both directions preserve a positive
power margin, though the coefficient and threshold may change. -/
theorem AHVR_CERTIFICATE_IFF_UNIFIED_SPECTRAL
    {U : UniversalCompletedLFamily} {κ : ℝ}
    (hκ : 0 < κ) (hReadout : AHVRReadoutTransfer κ) :
    GOLDBACH_AHVR_SPECTRAL_CERTIFICATE U κ ↔
      GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U := by
  change ProxyCertificate U (spectralPredictedTotal κ) ↔
    GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U
  rw [proxy_iff_coveredRH_and_margin, spectral_iff_coveredRH_and_margin]
  constructor
  · rintro ⟨hRH, hM⟩
    have hd := primitiveGRH_of_universal (coveredCoverage U) hRH
    exact ⟨hRH, quarterScaleMargin_of_error (hReadout hκ hd) hM⟩
  · rintro ⟨hRH, hM⟩
    have hd := primitiveGRH_of_universal (coveredCoverage U) hRH
    exact ⟨hRH, quarterScaleMargin_of_error
      (quarterScaleError_symm (hReadout hκ hd)) hM⟩

theorem EVENTUAL_STRONG_GOLDBACH_OF_AHVR_CERTIFICATE_AND_ADAPTERS
    {U : UniversalCompletedLFamily} {κ : ℝ}
    (hκ : 0 < κ) (h : GOLDBACH_AHVR_SPECTRAL_CERTIFICATE U κ)
    (hReadout : AHVRReadoutTransfer κ)
    (hSplit : BinaryFourierSplit)
    (hMajor : PoissonLelong.PrimitiveDirichletGRH → QuarterScaleMajorArcEstimate) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_SPECTRAL_AND_ADAPTERS
    ((AHVR_CERTIFICATE_IFF_UNIFIED_SPECTRAL hκ hReadout).mp h) hSplit hMajor

end GoldbachConjecture.AHVRSpectralReadout
