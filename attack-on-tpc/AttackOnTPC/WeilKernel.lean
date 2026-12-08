import AttackOnTPC.UniversalRHShiftedEdge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge

namespace AttackOnTPC.WeilKernel

/-! Literal sinc-square, two-band fixed frequency test. The native
arithmetic isolation and cutoff arguments are independent of RH.
The classical Guinand-Weil formula with this transform is an explicit
provider below, not an asserted native proof of the explicit formula. -/

def isolationRadius (n : ℕ) : ℝ :=
  min (frequency n - frequency (n - 1))
    (frequency (n + 1) - frequency n) / 2

private theorem frequency_mono_of_pos {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) : frequency m ≤ frequency n := by
  unfold frequency
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem frequency_strict_of_pos {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) : frequency m < frequency n := by
  unfold frequency
  exact Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

theorem radius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < isolationRadius n := by
  have hleft := frequency_strict_of_pos
    (show 0 < n - 1 by omega) (show n - 1 < n by omega)
  have hright := frequency_strict_of_pos
    (show 0 < n by omega) (show n < n + 1 by omega)
  unfold isolationRadius
  apply div_pos
  · simpa only [lt_min_iff] using
      And.intro (sub_pos.mpr hleft) (sub_pos.mpr hright)
  · norm_num

theorem radius_gap_bounds (n : ℕ) :
    2 * isolationRadius n ≤ frequency n - frequency (n - 1) ∧
    2 * isolationRadius n ≤ frequency (n + 1) - frequency n := by
  unfold isolationRadius
  constructor
  · have hmin := min_le_left
      (frequency n - frequency (n - 1))
      (frequency (n + 1) - frequency n)
    linarith
  · have hmin := min_le_right
      (frequency n - frequency (n - 1))
      (frequency (n + 1) - frequency n)
    linarith

theorem radius_lt_frequency {n : ℕ} (hn : 2 ≤ n) :
    isolationRadius n < frequency n := by
  have hnon : 0 ≤ frequency (n - 1) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n - 1 by omega))
  linarith [radius_pos hn, (radius_gap_bounds n).1]

def tent (d u : ℝ) : ℝ := max 0 (1 - |u| / d)

theorem tent_zero_of_gap {d u : ℝ} (hd : 0 < d) (hu : d ≤ |u|) :
    tent d u = 0 := by
  unfold tent
  have h : (1 : ℝ) ≤ |u| / d :=
    (le_div_iff₀ hd).2 (by simpa using hu)
  exact max_eq_left (by linarith)

def band (n : ℕ) (u : ℝ) : ℝ :=
  tent (isolationRadius n) (u - frequency n) +
    tent (isolationRadius n) (u + frequency n)

theorem band_zero {n : ℕ} (hn : 2 ≤ n) : band n 0 = 0 := by
  have h := radius_lt_frequency hn
  have hpos := radius_pos hn
  have hw : 0 ≤ frequency n := by linarith
  have hminus : isolationRadius n ≤ |0 - frequency n| := by
    simpa [abs_of_nonneg hw] using h.le
  have hplus : isolationRadius n ≤ |0 + frequency n| := by
    simpa [abs_of_nonneg hw] using h.le
  unfold band
  rw [tent_zero_of_gap hpos hminus, tent_zero_of_gap hpos hplus, add_zero]

theorem BAND_LOG_FREQUENCY_ISOLATION {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    band n (frequency m) = if m = n then 1 else 0 := by
  have hd := radius_pos hn
  have hnm : 0 ≤ frequency m :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hneg : isolationRadius n ≤ |frequency m + frequency n| := by
    linarith [radius_lt_frequency hn, le_abs_self (frequency m + frequency n)]
  unfold band
  rw [tent_zero_of_gap hd hneg, add_zero]
  by_cases he : m = n
  · subst m
    simp [tent]
  · rw [if_neg he]
    apply tent_zero_of_gap hd
    rcases lt_or_gt_of_ne he with hlt | hgt
    · have hle := frequency_mono_of_pos
        (show 0 < m by omega) (show m ≤ n - 1 by omega)
      linarith [(radius_gap_bounds n).1, neg_le_abs (frequency m - frequency n)]
    · have hle := frequency_mono_of_pos
        (show 0 < n + 1 by omega) (show n + 1 ≤ m by omega)
      linarith [(radius_gap_bounds n).2, le_abs_self (frequency m - frequency n)]

/-- Entire continuation on paper: replace real sinc and cosine by
complex sinc and cosine with the removable value at zero. -/
def realTest (n : ℕ) (t : ℝ) : ℝ :=
  isolationRadius n / Real.pi *
    (Real.sinc (isolationRadius n * t / 2))^2 *
    Real.cos (frequency n * t)

theorem realTest_continuous (n : ℕ) : Continuous (realTest n) := by
  unfold realTest
  exact (continuous_const.mul
    ((Real.continuous_sinc.comp (by fun_prop : Continuous
      (fun t : ℝ => isolationRadius n * t / 2))).pow 2)).mul
    (Real.continuous_cos.comp (by fun_prop : Continuous
      (fun t : ℝ => frequency n * t)))

def envelope (n : ℕ) : ℝ :=
  isolationRadius n / Real.pi * (1 + (2 / isolationRadius n)^2)

theorem envelope_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ envelope n := by
  unfold envelope
  have hd := radius_pos hn
  positivity

private theorem mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases h : x = 0
  · subst x
    simp
  · rw [Real.sinc_of_ne_zero h]
    field_simp [h]

/-- Concrete O((1+t^2)^(-1)) bound, valid for each fixed test. -/
theorem REAL_TEST_RESOLVENT_BOUND {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |realTest n t| ≤ envelope n / (1 + t^2) := by
  let d := isolationRadius n
  let s := Real.sinc (d * t / 2)
  let c := d / Real.pi
  have hd : 0 < d := radius_pos hn
  have hc : 0 ≤ c := div_nonneg hd.le Real.pi_pos.le
  have hs : s^2 ≤ 1 := by
    calc
      s^2 = |s|^2 := (sq_abs s).symm
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one _) _
      _ = 1 := by norm_num
  have hp : (d / 2) * (t * s) = Real.sin (d * t / 2) := by
    calc
      _ = (d * t / 2) * Real.sinc (d * t / 2) := by dsimp [s]; ring
      _ = _ := mul_sinc_eq_sin _
  have hab : (d / 2) * |t * s| = |Real.sin (d * t / 2)| := by
    rw [← abs_of_pos (show 0 < d / 2 by positivity), ← abs_mul, hp]
  have hb : |t * s| ≤ 2 / d := by
    apply (le_div_iff₀ hd).2
    have hsin := Real.abs_sin_le_one (d * t / 2)
    nlinarith only [hab, hsin]
  have hsq : (t * s)^2 ≤ (2 / d)^2 := by
    calc
      _ = |t * s|^2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hb _
  have hcos := Real.abs_cos_le_one (frequency n * t)
  have he : |realTest n t| = c * s^2 * |Real.cos (frequency n * t)| := by
    change |c * s^2 * Real.cos (frequency n * t)| =
      c * s^2 * |Real.cos (frequency n * t)|
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (sq_nonneg s)]
  have h0 : |realTest n t| ≤ c := by
    rw [he]
    calc
      _ ≤ c * s^2 * 1 := mul_le_mul_of_nonneg_left hcos
        (mul_nonneg hc (sq_nonneg s))
      _ ≤ c := by simpa using mul_le_mul_of_nonneg_left hs hc
  have h2 : t^2 * |realTest n t| ≤ c * (2 / d)^2 := by
    rw [he]
    calc
      _ = c * (t * s)^2 * |Real.cos (frequency n * t)| := by ring
      _ ≤ c * (t * s)^2 * 1 := mul_le_mul_of_nonneg_left hcos
        (mul_nonneg hc (sq_nonneg _))
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hsq hc
  apply (le_div_iff₀ (show 0 < 1 + t^2 by positivity)).2
  change |realTest n t| * (1 + t^2) ≤ c * (1 + (2 / d)^2)
  nlinarith only [h0, h2]

def cutoffTest (M n : ℕ) : LanglandsAssembly.TestFunction :=
  ⟨⟨fun t => compactCutoff (M : ℝ) t * realTest n t,
    (compactCutoff (M : ℝ)).continuous.mul (realTest_continuous n)⟩,
    (compactCutoff (M : ℝ)).hasCompactSupport.mul_right⟩

def zeroKernelWeight (t : ℝ) : ℝ :=
  (multiplicity principal t : ℝ) * (1 / (1 + t^2))

/-- The same zero-resolvent summability at horizontal anchor 1 and
vertical coordinate 0 as in the earlier fixed-anchor route. The
classical zero counting estimate proves it on paper. -/
def ZeroKernelSummable : Prop := Summable zeroKernelWeight

theorem zeroKernelSummable_of_anchor (hS : AnchorSummable principal) :
    ZeroKernelSummable := by
  unfold ZeroKernelSummable
  apply (hS 0).congr
  intro t
  simp [zeroKernelWeight, anchorKernel]

def spectralSum (n : ℕ) : ℝ :=
  ∑' t : ℝ, (multiplicity principal t : ℝ) * realTest n t

theorem test_zero_abs_summable (hS : ZeroKernelSummable)
    {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun t : ℝ => |(multiplicity principal t : ℝ) * realTest n t|) := by
  have hs : Summable (fun t : ℝ => envelope n * zeroKernelWeight t) :=
    hS.mul_left _
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro t
  have hm : 0 ≤ (multiplicity principal t : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg hm]
  calc
    _ ≤ (multiplicity principal t : ℝ) * (envelope n / (1 + t^2)) :=
      mul_le_mul_of_nonneg_left (REAL_TEST_RESOLVENT_BOUND hn t) hm
    _ = _ := by unfold zeroKernelWeight; ring

private theorem cutoff_le_one (M : ℕ) (t : ℝ) :
    compactCutoff (M : ℝ) t ≤ 1 := by
  change max 0 (min 1 ((M : ℝ) + 1 - |t|)) ≤ 1
  exact max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩

theorem WEIL_ZERO_CUTOFF_LIMIT (hS : ZeroKernelSummable)
    {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => zeroStatistic principal (cutoffTest M n))
      atTop (𝓝 (spectralSum n)) := by
  change Tendsto (fun M : ℕ => ∑' t : ℝ, (multiplicity principal t : ℝ) *
    (compactCutoff (M : ℝ) t * realTest n t)) atTop
    (𝓝 (∑' t : ℝ, (multiplicity principal t : ℝ) * realTest n t))
  apply tendsto_tsum_of_dominated_convergence (test_zero_abs_summable hS hn)
  · intro t
    obtain ⟨N, hN⟩ := exists_nat_ge |t|
    have he : (fun _ : ℕ => (multiplicity principal t : ℝ) * realTest n t) =ᶠ[atTop]
        (fun M : ℕ => (multiplicity principal t : ℝ) *
          (compactCutoff (M : ℝ) t * realTest n t)) := by
      filter_upwards [eventually_ge_atTop N] with M hM
      have hcast : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hc := compactCutoff_eq_one (M : ℝ) t (abs_le.mp (hN.trans hcast))
      simp [hc]
    exact tendsto_const_nhds.congr' he
  · apply Eventually.of_forall
    intro M t
    have hc := compactCutoff_nonneg (M : ℝ) t
    rw [Real.norm_eq_abs,
      show (multiplicity principal t : ℝ) * (compactCutoff (M : ℝ) t * realTest n t) =
        compactCutoff (M : ℝ) t * ((multiplicity principal t : ℝ) * realTest n t) by ring,
      abs_mul, abs_of_nonneg hc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (cutoff_le_one M t) (abs_nonneg ((multiplicity principal t : ℝ) * realTest n t))

/-- The real value of 2*h_n(i/2); the isolated band has no frequency-zero
term. The archimedean correction is the actual zeta digamma integral. -/
def correction (n : ℕ) : ℝ :=
  2 * isolationRadius n / Real.pi *
    (Real.sinh (isolationRadius n / 4) / (isolationRadius n / 4))^2 *
    Real.cosh (frequency n / 2) +
    (1 / (2 * Real.pi)) *
      ∫ t : ℝ, realTest n t * (Complex.digamma (point 0 t / 2)).re

def primeCoeff (m : ℕ) : ℝ :=
  if 2 ≤ m then ArithmeticFunction.vonMangoldt m / Real.sqrt (m : ℝ) else 0

def bandPrimeSum (n : ℕ) : ℝ :=
  ∑' m : ℕ, primeCoeff m * band n (frequency m)

theorem bandPrimeSum_eq {n : ℕ} (hn : 2 ≤ n) :
    bandPrimeSum n = primeCoeff n := by
  classical
  unfold bandPrimeSum
  rw [tsum_eq_single n]
  · rw [BAND_LOG_FREQUENCY_ISOLATION hn hn, if_pos rfl, mul_one]
  · intro m hm
    by_cases h2 : 2 ≤ m
    · rw [BAND_LOG_FREQUENCY_ISOLATION h2 hn, if_neg hm, mul_zero]
    · simp [primeCoeff, h2]

/-- Classical on-paper Guinand-Weil identity for the literal sinc-square
test, including identification of the critical-line multiplicities with
the principal entire xi zero divisor and its triangular Fourier transform.
The prime sum still appears, with its actual band weights. -/
def WeilBandFormula : Prop :=
  PrincipalStripRH → ∀ n : ℕ, 2 ≤ n →
    spectralSum n = correction n - Real.pi⁻¹ * bandPrimeSum n

def readoutScale (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (n : ℝ) / Real.log (n : ℝ)

def finiteReadout (M L n : ℕ) : ℝ :=
  if 2 ≤ n then readoutScale n *
    (correction n - primeStatistic principal L (cutoffTest M n)) else 0

def middleReadout (M n : ℕ) : ℝ :=
  if 2 ≤ n then readoutScale n *
    (correction n - zeroStatistic principal (cutoffTest M n)) else 0

def weilReadout (n : ℕ) : ℝ :=
  if 2 ≤ n then readoutScale n * (correction n - spectralSum n) else 0

theorem AHVRPNT_WEIL_INNER_LIMIT (hAHVR : AHVRPNT_UNCONDITIONAL)
    (M n : ℕ) :
    Tendsto (fun L : ℕ => finiteReadout M L n) atTop (𝓝 (middleReadout M n)) := by
  by_cases hn : 2 ≤ n
  · simp only [finiteReadout, middleReadout, if_pos hn]
    have h := hAHVR 1 principal DirichletCharacter.isPrimitive_one_level_one (cutoffTest M n)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub h)
  · simp [finiteReadout, middleReadout, hn]

theorem WEIL_READOUT_OUTER_LIMIT (hS : ZeroKernelSummable) (n : ℕ) :
    Tendsto (fun M : ℕ => middleReadout M n) atTop (𝓝 (weilReadout n)) := by
  by_cases hn : 2 ≤ n
  · simp only [middleReadout, weilReadout, if_pos hn]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (WEIL_ZERO_CUTOFF_LIMIT hS hn))
  · simp [middleReadout, weilReadout, hn]

theorem WEIL_EXACT_RATIO_READOUT (hW : WeilBandFormula) (hRH : PrincipalStripRH) :
    ExactRatioReadout weilReadout := by
  intro n hn
  have h := hW hRH n hn
  rw [bandPrimeSum_eq hn] at h
  have hs : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  unfold weilReadout
  rw [if_pos hn, h]
  unfold readoutScale QuarterGap.ratio primeCoeff
  rw [if_pos hn]
  field_simp [Real.pi_ne_zero, hs.ne', hl.ne'] <;> ring

end AttackOnTPC.WeilKernel
