import ZetaOddSoftMaster
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact rational seed 101/100 for zeta(7)

This is a finite pointwise certificate, NOT an irrationality proof.
The Euler-eta enclosure of the actual zeta value is an explicit analytical
provider. The integer recurrence and rational comparisons are intended to
be checked by Lean's ordinary decidability reduction, without native_decide.
Determinant accuracy and the elementary two-prime inequality are separate
providers. See Zeta7-Seed101.txt for their paper derivations.
-/

set_option autoImplicit false
noncomputable section

namespace ZetaOdd.Seed101

def seed : ℚ := 101 / 100

def precision : ℕ := 10 ^ 200

/-- State: binomial coefficient, binomial upper tail, signed fixed-point sum.
At index i, the first two entries equal choose(620,i) and
sum_{j=i+1}^620 choose(620,j). -/
def etaStep (st : ℕ × ℕ × ℤ) (i : ℕ) : ℕ × ℕ × ℤ :=
  let next := st.1 * (620 - i) / (i + 1)
  let term : ℤ := ((st.2.1 * (precision / (i + 1)^7) : ℕ) : ℤ)
  (next, st.2.1 - next, st.2.2 + (if i % 2 = 0 then term else -term))

def etaAccumulator : ℤ :=
  ((List.range 620).foldl etaStep (1, 2^620 - 1, 0)).2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem etaAccumulator_value : etaAccumulator = 431885753709477597814741382838460898113497032881995906933778526944861213486329079318082948822880995589700026841257628067157649807185284212329375225130643876329910895182933197995246720329854528258410788857218019642316137262396276044148498013044173098401491779292698362482449533007579073133032276378361772904884645997392421857509655763741944430357089078162519248184174462986174066059663856 := by
  decide

def etaMid : ℚ :=
  (64 * (etaAccumulator : ℚ)) / (63 * (2 : ℚ)^620 * (precision : ℚ))

def roundError : ℚ := (64 / 63 : ℚ) * (620 / (precision : ℚ))

def etaLower : ℚ := etaMid - roundError

def etaUpper : ℚ := etaMid + roundError + (64 / 63 : ℚ) / (2 : ℚ)^620

def decimalLower : ℚ := 1008349277381922826839797549849796759599863560565238706417283136571601478317355735346096968913851323968961453651491074887286777419840335440315798301033984562121069463585243906583353 / (10 : ℚ)^180

def decimalUpper : ℚ := 1008349277381922826839797549849796759599863560565238706417283136571601478317355735346096968913851323968961453651491074887286777419840335440315798301033984562121069463585243906583354 / (10 : ℚ)^180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 650 in
theorem eta_numeric_bounds :
    decimalLower ≤ etaLower ∧ etaUpper ≤ decimalUpper := by
  simp only [etaLower, etaUpper, etaMid, roundError, etaAccumulator_value,
    precision, decimalLower, decimalUpper]
  norm_num

/-- The actual analytic readout is not proved by evaluating the finite
rational recurrence. Its proof is the Euler-transformed eta integral plus
the binomial identity and the fixed-point error bound, recorded on paper. -/
def EtaReadout : Prop :=
  (etaLower : ℝ) ≤ ZetaOdd.zetaSeven ∧ ZetaOdd.zetaSeven ≤ (etaUpper : ℝ)

theorem zeta_decimal_enclosure (H : EtaReadout) :
    (decimalLower : ℝ) ≤ ZetaOdd.zetaSeven ∧
      ZetaOdd.zetaSeven ≤ (decimalUpper : ℝ) := by
  have hL : (decimalLower : ℝ) ≤ (etaLower : ℝ) := by
    exact_mod_cast eta_numeric_bounds.1
  have hU : (etaUpper : ℝ) ≤ (decimalUpper : ℝ) := by
    exact_mod_cast eta_numeric_bounds.2
  exact ⟨hL.trans H.1, H.2.trans hU⟩

def c99 : ℤ := 941054219036907324055801610771154479299786588357044015392283302574873047275350917929584227186017615916405488749115751286621507311570620531143863337925538492

def c100 : ℤ := 94105421903690732405580161077115447929978658835704401539228330257487304727535091792958422718601761591640548874911575128662150731157062053114386333792553849191

private theorem factorial99_value : (99 : ℕ).factorial = 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 := by
  decide

private theorem factorial100_value : (100 : ℕ).factorial = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 := by
  decide

set_option maxHeartbeats 5000000 in
theorem scaled99_bounds (H : EtaReadout) :
    (c99 : ℝ) - 89839 / 1000000 ≤ ((99 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven ∧
    ((99 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven ≤ (c99 : ℝ) - 89838 / 1000000 := by
  have h := zeta_decimal_enclosure H
  have hloQ : (c99 : ℚ) - 89839 / 1000000 ≤ ((99 : ℕ).factorial : ℚ) * decimalLower := by
    norm_num [factorial99_value, c99, decimalLower]
  have hhiQ : ((99 : ℕ).factorial : ℚ) * decimalUpper ≤ (c99 : ℚ) - 89838 / 1000000 := by
    norm_num [factorial99_value, c99, decimalUpper]
  have hlo : (c99 : ℝ) - 89839 / 1000000 ≤ ((99 : ℕ).factorial : ℝ) * (decimalLower : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hloQ
  have hhi : ((99 : ℕ).factorial : ℝ) * (decimalUpper : ℝ) ≤ (c99 : ℝ) - 89838 / 1000000 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hhiQ
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans hhi⟩

set_option maxHeartbeats 5000000 in
theorem scaled100_bounds (H : EtaReadout) :
    (c100 : ℝ) + 16184 / 1000000 ≤ ((100 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven ∧
    ((100 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven ≤ (c100 : ℝ) + 16185 / 1000000 := by
  have h := zeta_decimal_enclosure H
  have hloQ : (c100 : ℚ) + 16184 / 1000000 ≤ ((100 : ℕ).factorial : ℚ) * decimalLower := by
    norm_num [factorial100_value, c100, decimalLower]
  have hhiQ : ((100 : ℕ).factorial : ℚ) * decimalUpper ≤ (c100 : ℚ) + 16185 / 1000000 := by
    norm_num [factorial100_value, c100, decimalUpper]
  have hlo : (c100 : ℝ) + 16184 / 1000000 ≤ ((100 : ℕ).factorial : ℝ) * (decimalLower : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 hloQ
  have hhi : ((100 : ℕ).factorial : ℝ) * (decimalUpper : ℝ) ≤ (c100 : ℝ) + 16185 / 1000000 := by
    simpa using (Rat.cast_le (K := ℝ)).2 hhiQ
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans hhi⟩

theorem carry_value : c100 - 100 * c99 = -9 := by
  decide

/-- Direct bounded-denominator result for the actual zeta value. The
hypothesis is divisibility, not a bound on the magnitude of the fraction. -/
theorem ZETA7_SEED101_EXCLUDES_FACTORIAL_DENOMINATORS
    (H : EtaReadout) (r : ℚ) (hdvd : r.den ∣ (99 : ℕ).factorial) :
    ZetaOdd.zetaSeven ≠ (r : ℝ) := by
  intro hr
  obtain ⟨t, ht⟩ := hdvd
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  let b : ℤ := (t : ℤ) * r.num
  have hb : ((99 : ℕ).factorial : ℝ) * (r : ℝ) = (b : ℝ) := by
    dsimp [b]
    rw [Rat.cast_def, ht]
    push_cast
    field_simp [hd] <;> ring
  obtain ⟨hl, hu⟩ := scaled99_bounds H
  rw [hr, hb] at hl hu
  have hl' : (c99 : ℝ) - 1 < (b : ℝ) := by linarith
  have hu' : (b : ℝ) < (c99 : ℝ) := by linarith
  have hli : c99 - 1 < b := by exact_mod_cast hl'
  have hui : b < c99 := by exact_mod_cast hu'
  omega

theorem ZETA7_SEED101_EXCLUDES_DENOMINATORS_LE_99
    (H : EtaReadout) (r : ℚ) (h : r.den ≤ 99) :
    ZetaOdd.zetaSeven ≠ (r : ℝ) :=
  ZETA7_SEED101_EXCLUDES_FACTORIAL_DENOMINATORS H r
    (Nat.dvd_factorial (Nat.pos_of_ne_zero r.den_nz) h)

/-- Weaker than the paper Christoffel tail bound; it suffices to transfer
the rational enclosure to the actual determinant phase. -/
def DeterminantTail : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant n : ℝ)| ≤ 1 / (n : ℝ)

private theorem phase_accuracy_at (T : DeterminantTail) (k : ℕ)
    (hf : k.factorial ≤ (10 : ℕ)^158)
    (hn : (10 : ℕ)^170 ≤ SoftMaster.gridSize k) :
    |SoftMaster.factorialPhase k - (k.factorial : ℝ) * ZetaOdd.zetaSeven| ≤
      1 / 100000000 := by
  have hn1 : 1 ≤ SoftMaster.gridSize k := (by norm_num : 1 ≤ (10 : ℕ)^170).trans hn
  have hnr : (10 : ℝ)^170 ≤ (SoftMaster.gridSize k : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (SoftMaster.gridSize k : ℝ) := by
    exact_mod_cast (show 0 < SoftMaster.gridSize k by omega)
  have hfr : (k.factorial : ℝ) ≤ (10 : ℝ)^158 := by exact_mod_cast hf
  unfold SoftMaster.factorialPhase
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
  calc
    _ ≤ (k.factorial : ℝ) * (1 / (SoftMaster.gridSize k : ℝ)) :=
      mul_le_mul_of_nonneg_left (T _ hn1) (Nat.cast_nonneg _)
    _ = (k.factorial : ℝ) / (SoftMaster.gridSize k : ℝ) := by ring
    _ ≤ 1 / 100000000 := by
      apply (div_le_iff₀ hpos).2
      exact hfr.trans ((by norm_num : (10 : ℝ)^158 ≤ (1 / 100000000 : ℝ) * (10 : ℝ)^170).trans
        (mul_le_mul_of_nonneg_left hnr (by norm_num)))

set_option maxRecDepth 20000 in
theorem determinant_accuracy_99_100 (T : DeterminantTail) :
    |SoftMaster.factorialPhase 99 - ((99 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven| ≤
      1 / 100000000 ∧
    |SoftMaster.factorialPhase 100 - ((100 : ℕ).factorial : ℝ) * ZetaOdd.zetaSeven| ≤
      1 / 100000000 := by
  constructor
  · apply phase_accuracy_at T 99
    · decide
    · decide
  · apply phase_accuracy_at T 100
    · decide
    · decide

theorem determinant_phase99_bounds (H : EtaReadout) (T : DeterminantTail) :
    (c99 : ℝ) - 899 / 10000 ≤ SoftMaster.factorialPhase 99 ∧
    SoftMaster.factorialPhase 99 ≤ (c99 : ℝ) - 898 / 10000 := by
  have h := scaled99_bounds H
  have e := abs_le.mp (determinant_accuracy_99_100 T).1
  exact ⟨by linarith [h.1, e.1], by linarith [h.2, e.2]⟩

theorem determinant_phase100_bounds (H : EtaReadout) (T : DeterminantTail) :
    (c100 : ℝ) + 161 / 10000 ≤ SoftMaster.factorialPhase 100 ∧
    SoftMaster.factorialPhase 100 ≤ (c100 : ℝ) + 162 / 10000 := by
  have h := scaled100_bounds H
  have e := abs_le.mp (determinant_accuracy_99_100 T).2
  exact ⟨by linarith [h.1, e.1], by linarith [h.2, e.2]⟩

/-- Both selected integers are strictly within one half of the actual
phases, hence are their unique nearest integers. -/
theorem ZETA7_SEED101_FACTORIAL_CARRY
    (H : EtaReadout) (T : DeterminantTail) :
    |SoftMaster.factorialPhase 99 - (c99 : ℝ)| < 1 / 2 ∧
    |SoftMaster.factorialPhase 100 - (c100 : ℝ)| < 1 / 2 ∧
    c100 - 100 * c99 = -9 := by
  have h := determinant_phase99_bounds H T
  have j := determinant_phase100_bounds H T
  exact ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩,
    abs_lt.mpr ⟨by linarith [j.1], by linarith [j.2]⟩, carry_value⟩

def twoPrimeDefect (s x : ℝ) : ℝ :=
  Real.log 2 / Real.rpow 2 (s + 2) * (1 - Real.cos (4 * Real.pi * x)) +
  Real.log 3 / Real.rpow 3 (s + 2) * (1 - Real.cos (6 * Real.pi * x))

def twoPrimeNormalization (s : ℝ) : ℝ :=
  2 * Real.pi^2 * (Real.log 2 / Real.rpow 2 s + Real.log 3 / Real.rpow 3 s)

def seedWitness : ℝ :=
  9 / 16 - 10000 *
    (twoPrimeDefect (seed : ℝ) (SoftMaster.factorialPhase 99) /
      twoPrimeNormalization (seed : ℝ))

/-- Elementary sine lower bound and positive normalization, explicitly
separate from the finite arithmetic checker. -/
def TwoPrimeLocalLower : Prop :=
  ∀ (s x : ℝ) (b : ℤ), |x - (b : ℝ)| ≤ 1 / 6 →
    (1 / 4 : ℝ) * |x - (b : ℝ)|^2 ≤
      twoPrimeDefect s x / twoPrimeNormalization s

theorem AHVRPNT_ZETA7_SEED101_NEGATIVE
    (H : EtaReadout) (T : DeterminantTail) (P : TwoPrimeLocalLower) :
    seedWitness < -19 := by
  have h := determinant_phase99_bounds H T
  have hn : SoftMaster.factorialPhase 99 - (c99 : ℝ) ≤ 0 := by linarith [h.2]
  have hu : |SoftMaster.factorialPhase 99 - (c99 : ℝ)| ≤ 1 / 6 := by
    rw [abs_of_nonpos hn]
    linarith [h.1]
  have hl : (898 / 10000 : ℝ) ≤ |SoftMaster.factorialPhase 99 - (c99 : ℝ)| := by
    rw [abs_of_nonpos hn]
    linarith [h.2]
  have he := P (seed : ℝ) (SoftMaster.factorialPhase 99) c99 hu
  have hs : (898 / 10000 : ℝ)^2 ≤ |SoftMaster.factorialPhase 99 - (c99 : ℝ)|^2 := by
    nlinarith [sq_nonneg (|SoftMaster.factorialPhase 99 - (c99 : ℝ)| - (898 / 10000 : ℝ))]
  unfold seedWitness
  linarith

end ZetaOdd.Seed101
