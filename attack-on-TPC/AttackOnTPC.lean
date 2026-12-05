import LanglandsAssembly.AHVRPNTSharpCutoffClosure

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

end AttackOnTPC
