import AttackOnTPC.QuarterFrontier
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnTPC.FixedAnchor

/-! Fixed abscissa 3/2, ordered AHVRPNT limits, and Abel extraction.
No uniform moving-cutoff convergence or RH is asserted. -/

def anchorKernel (t γ : ℝ) : ℝ := 1 / (1 + (t - γ)^2)

theorem anchorKernel_nonneg (t γ : ℝ) : 0 ≤ anchorKernel t γ := by
  unfold anchorKernel
  positivity

def anchorTest (M : ℕ) (t : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun γ => compactCutoff (M : ℝ) γ * anchorKernel t γ,
    (compactCutoff (M : ℝ)).continuous.mul (by
      unfold anchorKernel
      apply continuous_const.div
      · fun_prop
      · intro γ
        positivity)⟩,
    (compactCutoff (M : ℝ)).hasCompactSupport.mul_right⟩

private theorem cutoff_le_one (M : ℕ) (γ : ℝ) :
    compactCutoff (M : ℝ) γ ≤ 1 := by
  change max 0 (min 1 ((M : ℝ) + 1 - |γ|)) ≤ 1
  exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

private theorem cutoff_tendsto (γ : ℝ) :
    Tendsto (fun M : ℕ => compactCutoff (M : ℝ) γ) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |γ|
  have he : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop]
      (fun M : ℕ => compactCutoff (M : ℝ) γ) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    have hc : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact (compactCutoff_eq_one (M : ℝ) γ
      (abs_le.mp (hN.trans hc))).symm
  exact tendsto_const_nhds.congr' he

def criticalAnchor (χ : DirichletCharacter ℂ 1) (t : ℝ) : ℝ :=
  ∑' γ : ℝ, (multiplicity χ γ : ℝ) * anchorKernel t γ

/-- Classically follows from the actual zero-counting bound. Native
summability of the literal analytic multiplicity family is kept explicit. -/
def AnchorSummable (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ t : ℝ, Summable (fun γ : ℝ =>
    (multiplicity χ γ : ℝ) * anchorKernel t γ)

theorem anchor_cutoff_limit (χ : DirichletCharacter ℂ 1)
    (hS : AnchorSummable χ) (t : ℝ) :
    Tendsto (fun M : ℕ => zeroStatistic χ (anchorTest M t))
      atTop (𝓝 (criticalAnchor χ t)) := by
  change Tendsto (fun M : ℕ => ∑' γ : ℝ, (multiplicity χ γ : ℝ) *
    (compactCutoff (M : ℝ) γ * anchorKernel t γ)) atTop
    (𝓝 (∑' γ : ℝ, (multiplicity χ γ : ℝ) * anchorKernel t γ))
  apply tendsto_tsum_of_dominated_convergence (hS t)
  · intro γ
    have hc : Tendsto (fun _ : ℕ => (multiplicity χ γ : ℝ) * anchorKernel t γ)
        atTop (𝓝 ((multiplicity χ γ : ℝ) * anchorKernel t γ)) :=
      tendsto_const_nhds
    convert hc.mul (cutoff_tendsto γ) using 1 <;>
      first | (funext M; ring) | ring
  · apply Eventually.of_forall
    intro M γ
    have hk := anchorKernel_nonneg t γ
    have hc := compactCutoff_nonneg (M : ℝ) γ
    have hm : 0 ≤ (multiplicity χ γ : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg hc hk))]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (cutoff_le_one M γ) hk) hm

/-- Two ordered limits: X tends to infinity for each fixed test, then
the compact support expands. No simultaneous moving-test assertion. -/
structure OrderedAnchor (χ : DirichletCharacter ℂ 1) where
  inner : ℝ → ℕ → ℝ
  value : ℝ → ℝ
  inner_limit : ∀ t M, Tendsto
    (fun X : ℕ => primeStatistic χ X (anchorTest M t))
    atTop (𝓝 (inner t M))
  outer_limit : ∀ t, Tendsto (inner t) atTop (𝓝 (value t))

def orderedAnchor (χ : DirichletCharacter ℂ 1)
    (h : SharpReconstruction χ) (hS : AnchorSummable χ) : OrderedAnchor χ where
  inner t M := zeroStatistic χ (anchorTest M t)
  value := criticalAnchor χ
  inner_limit t M := h (anchorTest M t)
  outer_limit t := anchor_cutoff_limit χ hS t

theorem orderedAnchor_value_exact (χ : DirichletCharacter ℂ 1)
    (h : SharpReconstruction χ) (hS : AnchorSummable χ)
    (A : OrderedAnchor χ) : A.value = criticalAnchor χ := by
  funext t
  have he : A.inner t = fun M => zeroStatistic χ (anchorTest M t) := by
    funext M
    exact tendsto_nhds_unique (A.inner_limit t M) (h (anchorTest M t))
  have ho := A.outer_limit t
  rw [he] at ho
  exact tendsto_nhds_unique ho (anchor_cutoff_limit χ hS t)

def frequency (n : ℕ) : ℝ := Real.log (n : ℝ)

theorem frequency_nonneg (n : ℕ) : 0 ≤ frequency n := by
  unfold frequency
  cases n with
  | zero => simp
  | succ n =>
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega))

theorem frequency_pos {n : ℕ} (hn : 2 ≤ n) : 0 < frequency n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem frequency_eq_target {m n : ℕ} (hn : 2 ≤ n)
    (h : frequency m = frequency n) : m = n := by
  by_cases hm : m = 0
  · subst m
    have hp := frequency_pos hn
    change 0 < Real.log (n : ℝ) at hp
    simp [frequency] at h
    linarith
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hmR hnR h
    exact_mod_cast he

/-- Rational Abel frequency kernel, extended at epsilon=0. -/
def abelKernel (ε u : ℝ) : ℝ :=
  if u = 0 then 1 else ε^2 / (ε^2 + u^2)

theorem abelKernel_bounds (ε u : ℝ) :
    0 ≤ abelKernel ε u ∧ abelKernel ε u ≤ 1 := by
  by_cases hu : u = 0
  · simp [abelKernel, hu]
  · have hd : 0 < ε^2 + u^2 := by positivity
    simp only [abelKernel, if_neg hu]
    refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
    linarith [sq_nonneg u]

theorem abelKernel_tendsto (u : ℝ) :
    Tendsto (fun ε : ℝ => abelKernel ε u) (𝓝 0)
      (𝓝 (if u = 0 then 1 else 0)) := by
  by_cases hu : u = 0
  · simp [abelKernel, hu]
  · have hcont : ContinuousAt (fun ε : ℝ => ε^2 / (ε^2 + u^2)) 0 :=
      (continuous_id.pow 2).continuousAt.div
        (((continuous_id.pow 2).add continuous_const).continuousAt)
        (by positivity)
    simpa [abelKernel, hu] using hcont.tendsto

/-- Absolute coefficients of the actual von Mangoldt L-series at 3/2. -/
def anchorCoeff (n : ℕ) : ℝ :=
  ‖LSeries.term (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
    (((3 : ℝ) / 2 : ℝ) : ℂ) n‖

theorem anchorCoeff_nonneg (n : ℕ) : 0 ≤ anchorCoeff n := norm_nonneg _

theorem anchorCoeff_summable : Summable anchorCoeff := by
  have h : LSeriesSummable
      (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ))
      (((3 : ℝ) / 2 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  exact summable_norm_iff.mpr h

theorem anchorCoeff_eq {n : ℕ} (hn : 2 ≤ n) :
    anchorCoeff n = ArithmeticFunction.vonMangoldt n /
      (n : ℝ) ^ (3 / 2 : ℝ) := by
  unfold anchorCoeff
  rw [LSeries.norm_term_eq, if_neg (show n ≠ 0 by omega),
    Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.ofReal_re]

def coefficientAbel (n : ℕ) (ε : ℝ) : ℝ :=
  ∑' m : ℕ, anchorCoeff m *
    (abelKernel ε (frequency m - frequency n) +
      abelKernel ε (frequency m + frequency n))

/-- Tannery extraction with a genuine summable bound. No uniformity
in the target n is needed: the Abel limit is taken separately for each n. -/
theorem COEFFICIENT_ABEL_EXACT {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (coefficientAbel n) (𝓝 0) (𝓝 (anchorCoeff n)) := by
  classical
  have hp := frequency_pos hn
  have hterm (m : ℕ) :
      Tendsto (fun ε : ℝ => anchorCoeff m *
        (abelKernel ε (frequency m - frequency n) +
          abelKernel ε (frequency m + frequency n))) (𝓝 0)
        (𝓝 (if m = n then anchorCoeff n else 0)) := by
    have hplus : frequency m + frequency n ≠ 0 := by
      linarith [frequency_nonneg m]
    have hc : Tendsto (fun _ : ℝ => anchorCoeff m) (𝓝 0)
        (𝓝 (anchorCoeff m)) := tendsto_const_nhds
    have h := hc.mul ((abelKernel_tendsto (frequency m - frequency n)).add
      (abelKernel_tendsto (frequency m + frequency n)))
    by_cases hm : m = n
    · subst m
      simpa [hplus] using h
    · have hminus : frequency m - frequency n ≠ 0 := by
        intro he
        exact hm (frequency_eq_target hn (sub_eq_zero.mp he))
      simpa [hminus, hplus, hm] using h
  have hsum : Summable (fun m : ℕ => 2 * anchorCoeff m) :=
    anchorCoeff_summable.mul_left 2
  have ht := tendsto_tsum_of_dominated_convergence hsum hterm
    (Eventually.of_forall (fun (ε : ℝ) (m : ℕ) => by
      have ha := anchorCoeff_nonneg m
      have h₁ := abelKernel_bounds ε (frequency m - frequency n)
      have h₂ := abelKernel_bounds ε (frequency m + frequency n)
      rw [Real.norm_of_nonneg (mul_nonneg ha (add_nonneg h₁.1 h₂.1))]
      calc
        _ ≤ anchorCoeff m * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [h₁.2, h₂.2]) ha
        _ = _ := mul_comm _ _))
  have hsingle : (∑' m : ℕ, if m = n then anchorCoeff n else 0) = anchorCoeff n := by
    rw [tsum_eq_single n]
    · simp
    · intro m hm
      simp [hm]
  simpa only [coefficientAbel, hsingle] using ht

def anchorSignal (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  (completionCorrection χ (point 1 t) + (point 1 t - 1)⁻¹).re - R t

def spectralAbel (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ)
    (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ t : ℝ, ε * Real.exp (-ε * |t|) * Real.cos (t * frequency n) *
    anchorSignal χ R t

/-- The outstanding fixed-anchor matching: classically derived on paper
from the critical-line Hadamard resolvent, the Euler log derivative,
and the elementary Abel cosine integral. It is not a consequence of
fixed-test reconstruction without the additional resolvent bridge. -/
def AnchorWindowIdentity (χ : DirichletCharacter ℂ 1) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε →
    spectralAbel χ (criticalAnchor χ) n ε = coefficientAbel n ε

def anchorScale (n : ℕ) : ℝ :=
  (n : ℝ) ^ (3 / 2 : ℝ) / frequency n

theorem anchorScale_mul_coeff {n : ℕ} (hn : 2 ≤ n) :
    anchorScale n * anchorCoeff n = QuarterGap.ratio n := by
  have hp : 0 < (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hl := frequency_pos hn
  rw [anchorCoeff_eq hn]
  unfold anchorScale QuarterGap.ratio frequency at *
  field_simp [hp.ne', hl.ne'] <;> ring

def normalizedReadout (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ)
    (n : ℕ) (ε : ℝ) : ℝ := anchorScale n * spectralAbel χ R n ε

theorem FIXED_ANCHOR_RATIO_READOUT (χ : DirichletCharacter ℂ 1)
    (hW : AnchorWindowIdentity χ) {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (normalizedReadout χ (criticalAnchor χ) n) (𝓝[>] 0)
      (𝓝 (QuarterGap.ratio n)) := by
  have ht : Tendsto (coefficientAbel n) (𝓝[>] (0 : ℝ)) (𝓝 (anchorCoeff n)) :=
    (COEFFICIENT_ABEL_EXACT hn).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => anchorScale n) (𝓝[>] (0 : ℝ))
      (𝓝 (anchorScale n)) := tendsto_const_nhds
  have h := hc.mul ht
  rw [anchorScale_mul_coeff hn] at h
  apply h.congr'
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  change 0 < ε at hε
  simp only [normalizedReadout, hW n hn ε hε]

/-- Pure spectral test of the limit, no moving dual error threshold. -/
def SpectralPrime (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ r : ℝ, (1 / 2 : ℝ) < r ∧
    Tendsto (normalizedReadout χ R n) (𝓝[>] 0) (𝓝 r)

theorem spectralPrime_iff_prime (χ : DirichletCharacter ℂ 1)
    (hW : AnchorWindowIdentity χ) {n : ℕ} (hn : 2 ≤ n) :
    SpectralPrime χ (criticalAnchor χ) n ↔ n.Prime := by
  have hlim := FIXED_ANCHOR_RATIO_READOUT χ hW hn
  constructor
  · rintro ⟨r, hr, h⟩
    have he := tendsto_nhds_unique h hlim
    exact (QuarterGap.prime_iff_half_lt_ratio hn).mpr (he ▸ hr)
  · intro hp
    exact ⟨QuarterGap.ratio n, (QuarterGap.prime_iff_half_lt_ratio hn).mp hp, hlim⟩

def CofinalSpectralPairs (χ : DirichletCharacter ℂ 1) (R : ℝ → ℝ) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, max B 2 ≤ n ∧ SpectralPrime χ R n ∧ SpectralPrime χ R (n + 2)

theorem TPC_IFF_FIXED_ANCHOR_SPECTRAL_PAIRS (χ : DirichletCharacter ℂ 1)
    (hW : AnchorWindowIdentity χ) :
    TwinPrimeConjecture ↔ CofinalSpectralPairs χ (criticalAnchor χ) := by
  constructor
  · intro h B
    obtain ⟨n, hn, hp, hq⟩ := h (max B 2)
    have hn2 : 2 ≤ n := (le_max_right B 2).trans hn
    exact ⟨n, hn, (spectralPrime_iff_prime χ hW hn2).mpr hp,
      (spectralPrime_iff_prime χ hW (show 2 ≤ n + 2 by omega)).mpr hq⟩
  · intro h B
    obtain ⟨n, hn, hp, hq⟩ := h B
    have hn2 : 2 ≤ n := (le_max_right B 2).trans hn
    exact ⟨n, (le_max_left B 2).trans hn, (spectralPrime_iff_prime χ hW hn2).mp hp,
      (spectralPrime_iff_prime χ hW (show 2 ≤ n + 2 by omega)).mp hq⟩

/-- AHVRPNT supplies the exact interpretation of the ordered arithmetic
anchor. The new pair-positivity input is explicitly TPC-equivalent under
the anchor window match, not a purported proof of that input. -/
theorem AHVRPNT_HVR_GP_GGH_FIXED_ANCHOR_TPC
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hS : AnchorSummable χ) (A : OrderedAnchor χ)
    (hW : AnchorWindowIdentity χ) (hPair : CofinalSpectralPairs χ A.value) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have hA := orderedAnchor_value_exact χ (hAHVR 1 χ hχ) hS A
  rw [hA] at hPair
  have h := (TPC_IFF_FIXED_ANCHOR_SPECTRAL_PAIRS χ hW).mpr hPair
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp h, TPC_IFF_GGH_TAIL_SATURATION.mp h, h⟩

end AttackOnTPC.FixedAnchor
