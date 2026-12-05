import AttackOnTPC.FiniteDual

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnTPC

/-!
Conditional lateral GGH arithmetic research endpoint. The literal sharp AHVRPNT
hypothesis is imported as a proposition, not discharged by an axiom here.
The finite dual readout and moving-test cofinal margin are explicit providers.
This is not a proof of TPC from AHVRPNT alone, nor an NSE goal change.
-/

def TwinAt (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

/-- Literal cofinal formulation of the twin prime conjecture. -/
def TwinPrimeConjecture : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ TwinAt n

def gramDiagonal (n : ℕ) : ℝ := by
  classical
  exact if TwinAt n then 1 else 0

def gpDiagonal (n : ℕ) : ℝ := gramDiagonal n / 2

/-- Diagonal-coordinate version of the arithmetic GGH tail saturation. -/
def GGHTailSaturation : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ gramDiagonal n = 1

/-- Coordinate GP floor. The binary diagonal upgrades any positive floor
to the exact saturation value 1/2. -/
def GPTailFloor : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧ c ≤ gpDiagonal n

theorem TPC_IFF_GGH_TAIL_SATURATION :
    TwinPrimeConjecture ↔ GGHTailSaturation := by
  classical
  constructor
  · intro h R
    obtain ⟨n, hn, ht⟩ := h R
    exact ⟨n, hn, by simp [gramDiagonal, ht]⟩
  · intro h R
    obtain ⟨n, hn, hg⟩ := h R
    refine ⟨n, hn, ?_⟩
    by_contra ht
    simp [gramDiagonal, ht] at hg

theorem TPC_IFF_GP_TAIL_FLOOR :
    TwinPrimeConjecture ↔ GPTailFloor := by
  classical
  constructor
  · intro h
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro R
    obtain ⟨n, hn, ht⟩ := h R
    exact ⟨n, hn, by simp [gpDiagonal, gramDiagonal, ht]⟩
  · rintro ⟨c, hc, h⟩ R
    obtain ⟨n, hn, hg⟩ := h R
    refine ⟨n, hn, ?_⟩
    by_contra ht
    have hc0 : c ≤ 0 := by
      simpa [gpDiagonal, gramDiagonal, ht] using hg
    exact (not_le_of_gt hc) hc0

/-- Prime-only weight, as opposed to all proper prime powers. -/
def primeWeight (n : ℕ) : ℝ := by
  classical
  exact if n.Prime then Real.log (n : ℝ) else 0

/-- Compact dual tests may depend on the arithmetic cutoff and coordinate.
At modulus one the exact correction includes the continuous pole integral.
The factor n^sigma is absorbed into the dual test. -/
structure MovingTests where
  test : ℕ → ℕ → C_c(ℝ, ℝ)

def correctionResponse (χ : DirichletCharacter ℂ 1)
    (X : ℕ) (t : ℝ) : ℝ :=
  (completionCorrection χ (responsePoint X t) +
    (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-responsePoint X t))).re

def correctionReadout (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  Real.pi * weightedStatistic (correctionResponse χ X) (D.test X n)

def finiteReadout (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  correctionReadout χ D X n -
    Real.pi * primeStatistic χ X (D.test X n)

def spectralReadout (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  correctionReadout χ D X n -
    Real.pi * zeroStatistic χ (D.test X n)

/-- Exact finite dual inversion is a visible provider, not an asserted proof. -/
def FiniteDualInversion (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  ∀ X n : ℕ, 2 ≤ n → n ≤ X →
    finiteReadout χ D X n = ArithmeticFunction.vonMangoldt n

/-- The first term removes proper prime powers; the second is the actual
moving-test AHVRPNT discrepancy, with exact finite inversion. -/
def readoutError (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  |primeWeight n - ArithmeticFunction.vonMangoldt n| +
    |finiteReadout χ D X n - spectralReadout χ D X n|

theorem READOUT_ERROR_IDENTITY (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) :
    finiteReadout χ D X n - spectralReadout χ D X n =
      Real.pi * (zeroStatistic χ (D.test X n) -
        primeStatistic χ X (D.test X n)) := by
  unfold finiteReadout spectralReadout
  ring

theorem prime_readout_error_bound (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    {X n : ℕ} (hn : 2 ≤ n) (hX : n ≤ X) :
    |primeWeight n - spectralReadout χ D X n| ≤ readoutError χ D X n := by
  unfold readoutError
  rw [hD X n hn hX]
  rw [show primeWeight n - spectralReadout χ D X n =
    (primeWeight n - ArithmeticFunction.vonMangoldt n) +
      (ArithmeticFunction.vonMangoldt n - spectralReadout χ D X n) by ring]
  exact abs_add_le _ _

/-- Coordinate product stability; avoids any hidden uniform inverse-Gram bound. -/
private theorem product_lower (a b z w e f : ℝ)
    (he : |a - z| ≤ e) (hf : |b - w| ≤ f) :
    z * w - (|z| * f + |w| * e + e * f) ≤ a * b := by
  have he0 : 0 ≤ e := le_trans (abs_nonneg _) he
  have hz : |z * (b - w)| ≤ |z| * f := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  have hw : |w * (a - z)| ≤ |w| * e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hcross : |(a - z) * (b - w)| ≤ e * f := by
    rw [abs_mul]
    exact mul_le_mul he hf (abs_nonneg _) he0
  have hz' := neg_abs_le (z * (b - w))
  have hw' := neg_abs_le (w * (a - z))
  have hc' := neg_abs_le ((a - z) * (b - w))
  calc
    _ ≤ z * w + z * (b - w) + w * (a - z) + (a - z) * (b - w) := by
      linarith only [hz, hw, hcross, hz', hw', hc']
    _ = a * b := by ring

/-- Per-coordinate lower spectral margin for the shifted prime-only product. -/
def shiftedMargin (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  let z := spectralReadout χ D X n
  let w := spectralReadout χ D X (n + 2)
  let e := readoutError χ D X n
  let f := readoutError χ D X (n + 2)
  z * w - (|z| * f + |w| * e + e * f)

def tailMargin (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (R X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (max R 2) (X - 1), shiftedMargin χ D X n

/-- We ask only for a strictly positive margin in every arithmetic tail,
not a Hardy-Littlewood asymptotic or a positive density. -/
def CofinalShiftedSpectralMargin (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  ∀ R : ℕ, ∃ X : ℕ, 0 < tailMargin χ D R X

theorem TPC_OF_COFINAL_SHIFTED_SPECTRAL_MARGIN
    (χ : DirichletCharacter ℂ 1) (D : MovingTests)
    (hD : FiniteDualInversion χ D)
    (h : CofinalShiftedSpectralMargin χ D) : TwinPrimeConjecture := by
  classical
  intro R
  obtain ⟨X, hX⟩ := h R
  have hs : tailMargin χ D R X ≤
      ∑ n ∈ Finset.Ico (max R 2) (X - 1),
        primeWeight n * primeWeight (n + 2) := by
    unfold tailMargin
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    have hn2 : 2 ≤ n := le_trans (le_max_right R 2) hlo
    have hnX : n + 2 ≤ X := by omega
    exact product_lower (primeWeight n) (primeWeight (n + 2))
      (spectralReadout χ D X n) (spectralReadout χ D X (n + 2))
      (readoutError χ D X n) (readoutError χ D X (n + 2))
      (prime_readout_error_bound χ D hD hn2 (by omega))
      (prime_readout_error_bound χ D hD (by omega) hnX)
  by_contra hnone
  have hz : (∑ n ∈ Finset.Ico (max R 2) (X - 1),
      primeWeight n * primeWeight (n + 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hRn : R ≤ n := le_trans (le_max_left R 2) (Finset.mem_Ico.mp hn).1
    by_cases hp : n.Prime
    · have hq : ¬ (n + 2).Prime := fun hq => hnone ⟨n, hRn, hp, hq⟩
      simp [primeWeight, hp, hq]
    · simp [primeWeight, hp]
  linarith

/-- The open analytical implication: fixed-test AHVRPNT must supply a
positive cofinal moving-test shifted spectral margin. -/
def MovingMarginProvider (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  SharpReconstruction χ → CofinalShiftedSpectralMargin χ D

/-- Conditional endpoint on the literal project AHVRPNT input.
The only new mathematical providers are explicit arguments. -/
theorem AHVRPNT_GP_SHIFTED_SPECTRAL_MARGIN_2
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hMargin : MovingMarginProvider χ D) :
    TwinPrimeConjecture :=
  TPC_OF_COFINAL_SHIFTED_SPECTRAL_MARGIN χ D hD
    (hMargin (hAHVR 1 χ hχ))

theorem AHVRPNT_GP_GGH_TPC
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hMargin : MovingMarginProvider χ D) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have h := AHVRPNT_GP_SHIFTED_SPECTRAL_MARGIN_2 χ hχ D hD hAHVR hMargin
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp h, TPC_IFF_GGH_TAIL_SATURATION.mp h, h⟩


/-- Positive lower endpoint of the certified prime-weight interval. -/
def coordinateLower (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) : ℝ :=
  spectralReadout χ D X n - readoutError χ D X n

theorem coordinateLower_le_primeWeight (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    {X n : ℕ} (hn : 2 ≤ n) (hX : n ≤ X) :
    coordinateLower χ D X n ≤ primeWeight n := by
  have hb := prime_readout_error_bound χ D hD hn hX
  have hneg := neg_abs_le (primeWeight n - spectralReadout χ D X n)
  unfold coordinateLower
  linarith

theorem prime_of_coordinateLower_pos (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    {X n : ℕ} (hn : 2 ≤ n) (hX : n ≤ X)
    (h : 0 < coordinateLower χ D X n) : n.Prime := by
  classical
  have hp := h.trans_le (coordinateLower_le_primeWeight χ D hD hn hX)
  by_contra hnprime
  simpa [primeWeight, hnprime] using hp

/-- Only one pair of positive certified coordinate intervals per tail is
needed. No errors from unrelated coordinates need to be summed. -/
def CofinalCoordinateMargin (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  ∀ R : ℕ, ∃ X n : ℕ, max R 2 ≤ n ∧ n + 2 ≤ X ∧
    0 < coordinateLower χ D X n ∧ 0 < coordinateLower χ D X (n + 2)

theorem TPC_OF_COFINAL_COORDINATE_MARGIN
    (χ : DirichletCharacter ℂ 1) (D : MovingTests)
    (hD : FiniteDualInversion χ D)
    (h : CofinalCoordinateMargin χ D) : TwinPrimeConjecture := by
  intro R
  obtain ⟨X, n, hn, hX, hp, hq⟩ := h R
  have hn2 : 2 ≤ n := (le_max_right R 2).trans hn
  exact ⟨n, (le_max_left R 2).trans hn,
    prime_of_coordinateLower_pos χ D hD hn2 (by omega) hp,
    prime_of_coordinateLower_pos χ D hD (by omega) hX hq⟩

/-- The remaining analytical provider is now localized at one shifted pair. -/
def CoordinateMarginProvider (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) : Prop :=
  SharpReconstruction χ → CofinalCoordinateMargin χ D

theorem AHVRPNT_GP_GGH_TPC_COORDINATE_FRONTIER
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (D : MovingTests) (hD : FiniteDualInversion χ D)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hMargin : CoordinateMarginProvider χ D) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have h := TPC_OF_COFINAL_COORDINATE_MARGIN χ D hD
    (hMargin (hAHVR 1 χ hχ))
  exact ⟨TPC_IFF_GP_TAIL_FLOOR.mp h, TPC_IFF_GGH_TAIL_SATURATION.mp h, h⟩


section LiteralFiniteDual

open FiniteDual

private theorem principal_twistCoeff (χ : DirichletCharacter ℂ 1) (m : ℕ) :
    twistCoeff χ m = (ArithmeticFunction.vonMangoldt m : ℂ) := by
  unfold twistCoeff
  rw [show (m : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul]

private theorem principal_term_real (χ : DirichletCharacter ℂ 1)
    (X m : ℕ) (t : ℝ) :
    (LSeries.term (twistCoeff χ) (responsePoint X t) m).re =
      (ArithmeticFunction.vonMangoldt m * logWeight X m) *
        Real.cos (t * Real.log (m : ℝ)) := by
  by_cases hm : m = 0
  · subst m
    simp
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [LSeries.term_of_ne_zero hm, principal_twistCoeff, div_eq_mul_inv,
    ← Complex.cpow_neg, Complex.re_ofReal_mul,
    Complex.cpow_def_of_ne_zero hmC, ← Complex.natCast_log, Complex.exp_re]
  have hre : ((Real.log (m : ℝ) : ℂ) * -responsePoint X t).re =
      Real.log (m : ℝ) * -(1 / 2 + width X) := by
    simp [responsePoint, point, Complex.mul_re]
  have him : ((Real.log (m : ℝ) : ℂ) * -responsePoint X t).im =
      -(t * Real.log (m : ℝ)) := by
    simp [responsePoint, point, Complex.mul_im] <;> ring
  rw [hre, him, Real.cos_neg]
  unfold logWeight
  ring

theorem principal_primeSum_real (χ : DirichletCharacter ℂ 1)
    (X : ℕ) (t : ℝ) :
    (primeSum χ X (responsePoint X t)).re =
      ∑ m ∈ Finset.range (X + 1),
        (ArithmeticFunction.vonMangoldt m * logWeight X m) *
          Real.cos (t * Real.log (m : ℝ)) := by
  unfold primeSum
  change Complex.reAddGroupHom (∑ m ∈ Finset.range (X + 1),
    LSeries.term (twistCoeff χ) (responsePoint X t) m) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact principal_term_real χ X m t

theorem correction_minus_approx_cosine (χ : DirichletCharacter ℂ 1)
    (X : ℕ) (t : ℝ) :
    correctionResponse χ X t - approxResponse χ X t =
      ∑ m ∈ Finset.range (X + 1),
        (ArithmeticFunction.vonMangoldt m * logWeight X m) *
          Real.cos (t * Real.log (m : ℝ)) := by
  have hp := principal_primeSum_real χ X t
  unfold correctionResponse approxResponse correctedPrimeSum
  simp only [if_pos rfl, Complex.add_re, Complex.sub_re]
  linarith only [hp]

private theorem correctionResponse_continuous (χ : DirichletCharacter ℂ 1) (X : ℕ) :
    Continuous (correctionResponse χ X) := by
  have he : correctionResponse χ X = fun t => approxResponse χ X t +
      ∑ m ∈ Finset.range (X + 1),
        (ArithmeticFunction.vonMangoldt m * logWeight X m) *
          Real.cos (t * Real.log (m : ℝ)) := by
    funext t
    have h := correction_minus_approx_cosine χ X t
    linarith
  rw [he]
  apply (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ X).add
  apply continuous_finsetSum
  intro m hm
  fun_prop

theorem finiteReadout_eq_cosine (χ : DirichletCharacter ℂ 1)
    (D : MovingTests) (X n : ℕ) :
    finiteReadout χ D X n = ∑ m ∈ Finset.range (X + 1),
      (ArithmeticFunction.vonMangoldt m * logWeight X m) *
        moment (D.test X n) (Real.log (m : ℝ)) := by
  let f := D.test X n
  have hc : Integrable (fun t : ℝ => f t * correctionResponse χ X t) :=
    (f.continuous.mul (correctionResponse_continuous χ X)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have ha : Integrable (fun t : ℝ => f t * approxResponse χ X t) :=
    (f.continuous.mul (AHVRPNT_APPROX_RESPONSE_CONTINUOUS χ X)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  unfold finiteReadout correctionReadout primeStatistic weightedStatistic
  change Real.pi * (Real.pi⁻¹ * ∫ t : ℝ, f t * correctionResponse χ X t) -
    Real.pi * (Real.pi⁻¹ * ∫ t : ℝ, f t * approxResponse χ X t) = _
  simp only [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  rw [← integral_sub hc ha]
  calc
    _ = ∫ t : ℝ, ∑ m ∈ Finset.range (X + 1),
        (ArithmeticFunction.vonMangoldt m * logWeight X m) *
          (f t * Real.cos (t * Real.log (m : ℝ))) := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← mul_sub, correction_minus_approx_cosine, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro m hm
        rw [integral_const_mul]
        rfl
      · intro m hm
        exact (moment_integrable f (Real.log (m : ℝ))).const_mul _

/-- Prime-independent exact test family selected from the translation
annihilator construction. -/
def logarithmicDualTests : MovingTests :=
  ⟨Classical.choose exists_logarithmic_test_family⟩

theorem logarithmicDualTests_spec (X n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X)
    (m : ℕ) (hm : 2 ≤ m) (hmX : m ≤ X) :
    logWeight X m * moment (logarithmicDualTests.test X n) (Real.log (m : ℝ)) =
      if m = n then 1 else 0 :=
  Classical.choose_spec exists_logarithmic_test_family X n hn hnX m hm hmX

/-- The original finite dual inversion obligation, with no AHVRPNT or
arithmetic correlation premise. -/
theorem LOGARITHMIC_FINITE_DUAL_INVERSION (χ : DirichletCharacter ℂ 1) :
    FiniteDualInversion χ logarithmicDualTests := by
  classical
  intro X n hn hnX
  rw [finiteReadout_eq_cosine, Finset.sum_eq_single n]
  · rw [mul_assoc, logarithmicDualTests_spec X n hn hnX n hn hnX, if_pos rfl, mul_one]
  · intro m hm hmn
    have hmX : m ≤ X := by
      have hh := Finset.mem_range.mp hm
      omega
    by_cases hm2 : 2 ≤ m
    · rw [mul_assoc, logarithmicDualTests_spec X n hn hnX m hm2 hmX,
        if_neg hmn, mul_zero]
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- Conditional receiver reduced to one genuinely arithmetic moving-test
provider, in addition to the standing AHVRPNT premise. -/
theorem AHVRPNT_GP_GGH_TPC_ONE_PROVIDER
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive)
    (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hMargin : CoordinateMarginProvider χ logarithmicDualTests) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture :=
  AHVRPNT_GP_GGH_TPC_COORDINATE_FRONTIER χ hχ logarithmicDualTests
    (LOGARITHMIC_FINITE_DUAL_INVERSION χ) hAHVR hMargin

end LiteralFiniteDual

end AttackOnTPC
