import AHVRDiagonalGRH
import AHVRPrimeBoundary
import AHVRPrimeZeroSum
import AHVRPrimeLogCutoff

/-! The classical truncated explicit formula and a reciprocal-zero count
give the raw twisted prime-number estimate under textbook Dirichlet GRH.
The zero sums use the analytic orders of the actual Dirichlet L-function. -/

noncomputable section

open Set
open scoped BigOperators

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- All distinct nontrivial zeros up to the indicated absolute height. -/
def IsTruncatedLZeroSet (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ, ρ ∈ Z ↔ CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ T

/-- The zero sum which is subtracted in the explicit formula for the
centered Chebyshev function. -/
def truncatedLZeroSum (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (x : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (x : ℂ) ^ ρ / ρ

/-- A sharp explicit formula at some height between x and 2x, with a
log-squared remainder. Constants may depend on the fixed character. -/
def TruncatedCharacterExplicitFormula (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, 2 ≤ x → ∃ T ∈ Icc x (2 * x), ∃ Z : Finset ℂ,
    IsTruncatedLZeroSet χ T Z ∧
    ‖psiError χ x + truncatedLZeroSum χ Z x‖ ≤ R * (1 + Real.log x) ^ 2

/-- Reciprocal mass of all nontrivial zeros up to height T, with multiplicity. -/
def CharacterReciprocalZeroBound (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsTruncatedLZeroSet χ T Z →
    (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖) ≤ M * (1 + Real.log T) ^ 2

theorem norm_truncatedLZeroSum_le
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) {T x : ℝ} {Z : Finset ℂ}
    (hZ : IsTruncatedLZeroSet χ T Z) (hx : 0 < x) :
    ‖truncatedLZeroSum χ Z x‖ ≤ x ^ (1 / 2 : ℝ) *
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖ := by
  classical
  unfold truncatedLZeroSum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  have hline : ρ.re = (1 / 2 : ℝ) := hGRH q χ ρ ((hZ ρ).mp hρ).1
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx, hline]
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

private theorem psiError_le_two_of_lt_two (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 < x) (hx2 : x < 2) : ‖psiError χ x‖ ≤ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hfloor : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff hx0.le).mpr (by
    simpa only [Nat.cast_one, one_add_one_eq_two] using And.intro hx.le hx2)
  have hsum : psiSum χ x = 0 := by
    unfold psiSum
    rw [hfloor]
    apply Finset.sum_eq_zero
    intro n hn
    have hn1 : n ≤ 1 := (Finset.mem_Icc.mp hn).2
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp [twistCoeff, ArithmeticFunction.vonMangoldt_apply_one]
  by_cases hq : q = 1
  · simpa [psiError, hsum, principalIndicator, hq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0] using hx2.le
  · simp [psiError, hsum, principalIndicator, hq]

/-- Textbook GRH places every zero in the finite formula on the critical
line. The remaining inputs are the explicit-formula remainder and the
reciprocal-zero count, each with constants for the single character. -/
theorem rawCharacterEstimate_of_truncatedExplicitFormula
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) (hFormula : TruncatedCharacterExplicitFormula χ)
    (hMass : CharacterReciprocalZeroBound χ) : RawCharacterEstimate χ := by
  obtain ⟨R, hR, hF⟩ := hFormula
  obtain ⟨M, hM, hCount⟩ := hMass
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨1 + Real.log 2, R + M + 2, by linarith, by linarith, ?_⟩
  intro x hx
  change 1 < x at hx
  have hx0 := zero_lt_one.trans hx
  let U := 1 + Real.log 2 + Real.log x
  let H := x ^ (1 / 2 : ℝ)
  change ‖psiError χ x‖ ≤ (R + M + 2) * U ^ 2 * H
  have hlx := Real.log_nonneg hx.le
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hH : 1 ≤ H := Real.one_le_rpow hx.le (by norm_num)
  have hU2 : 1 ≤ U ^ 2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hU 2)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  by_cases hx2 : 2 ≤ x
  · obtain ⟨T, hT, Z, hZ, hrem⟩ := hF x hx2
    have hT0 : 0 < T := hx0.trans_le hT.1
    have hlogT : Real.log T ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
      exact Real.log_le_log hT0 hT.2
    have hT1 : 1 ≤ T := hx.le.trans hT.1
    have hT2 : (1 + Real.log T) ^ 2 ≤ U ^ 2 := by
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hT1] : 0 ≤ 1 + Real.log T)
        (show 1 + Real.log T ≤ U by dsimp [U]; linarith) 2
    have hxSq : (1 + Real.log x) ^ 2 ≤ U ^ 2 := by
      exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log x)
        (show 1 + Real.log x ≤ U by dsimp [U]; linarith) 2
    have hsum := (norm_truncatedLZeroSum_le hGRH χ hZ hx0).trans
      (mul_le_mul_of_nonneg_left
        ((hCount T (hx2.trans hT.1) Z hZ).trans (mul_le_mul_of_nonneg_left hT2 hM)) hH0)
    have herr : ‖psiError χ x + truncatedLZeroSum χ Z x‖ ≤ R * U^2 * H :=
      (hrem.trans (mul_le_mul_of_nonneg_left hxSq hR)).trans
        (le_mul_of_one_le_right (mul_nonneg hR (sq_nonneg U)) hH)
    calc
      ‖psiError χ x‖ = ‖(psiError χ x + truncatedLZeroSum χ Z x) - truncatedLZeroSum χ Z x‖ := by
        rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ R * U^2 * H + H * (M * U^2) := add_le_add herr hsum
      _ = (R + M) * U^2 * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg U)) hH0
  · calc
      ‖psiError χ x‖ ≤ 2 := psiError_le_two_of_lt_two χ hx (lt_of_not_ge hx2)
      _ ≤ R + M + 2 := by linarith
      _ ≤ (R + M + 2) * U^2 := le_mul_of_one_le_right (by linarith) hU2
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by linarith) (sq_nonneg U)) hH

end AHVR.PrimeReconstruction

namespace AHVR.PrimeReconstruction

/-- Counts L-function zeros by absolute imaginary part, including multiplicity.
The constants may depend on the character. -/
def CharacterDyadicZeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (T : ℝ) (Z : Finset ℂ), IsTruncatedLZeroSet χ T Z →
    (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 1), (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ B ∧
    ∀ j : ℕ, (∑ ρ ∈ Z.filter (fun ρ => (2 : ℝ)^j < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ)^(j+1)),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ A * ((j : ℝ) + 1) * (2 : ℝ)^j

theorem reciprocalZeroBound_of_dyadicCount {q : ℕ} [NeZero q]
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) (hCounts : CharacterDyadicZeroCount χ) :
    CharacterReciprocalZeroBound χ := by
  classical
  obtain ⟨A, B, hA, hB, hc⟩ := hCounts
  let D : ℝ := 1 + (Real.log 2)⁻¹
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hli : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr hl).le
  refine ⟨2 * B + A * D^2, by positivity, ?_⟩
  intro T hT Z hZ
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let K : ℕ := ⌈Real.log T / Real.log 2⌉₊
  have hTK : T ≤ (2 : ℝ)^K := by
    apply (Real.log_le_log_iff hT0 (by positivity : 0 < (2 : ℝ)^K)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil (Real.log T / Real.log 2))
  have hK : (K : ℝ) ≤ D * (1 + Real.log T) := by
    calc
      (K : ℝ) ≤ Real.log T / Real.log 2 + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg hlog hl.le)).le
      _ ≤ D * (1 + Real.log T) := by
        change Real.log T / Real.log 2 + 1 ≤ (1 + (Real.log 2)⁻¹) * (1 + Real.log T)
        rw [div_eq_mul_inv]
        linarith only [hli, hlog]
  have hKsq := pow_le_pow_left₀ (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hK 2
  have hw : (1 : ℝ) ≤ (1 + Real.log T)^2 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (show 1 ≤ 1 + Real.log T by linarith) 2
  obtain ⟨hlo, hhi⟩ := hc T Z hZ
  have hline (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1 / 2 :=
    hGRH q χ ρ ((hZ ρ).mp hρ).1
  have hband := dyadic_zero_reciprocal_bound Z (fun ρ => ρ)
    (analyticOrderNatAt χ.LFunction) K A B 0 hA hline hlo
    (fun j _ => by simpa only [zero_add] using hhi j)
  have hcut : Z.filter (fun ρ => |ρ.im| ≤ (2 : ℝ)^K) = Z :=
    Finset.filter_eq_self.mpr (fun ρ hρ => ((hZ ρ).mp hρ).2.trans hTK)
  change (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ (2 : ℝ)^K),
    (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖) ≤ 2 * B + A * (K : ℝ) * (0 + (K : ℝ)) at hband
  rw [hcut, zero_add] at hband
  calc
    _ ≤ 2 * B + A * (K : ℝ)^2 := by simpa only [pow_two, mul_assoc] using hband
    _ ≤ (2 * B) * (1 + Real.log T)^2 + A * (D * (1 + Real.log T))^2 :=
      add_le_add (le_mul_of_one_le_right (by linarith : 0 ≤ 2 * B) hw)
        (mul_le_mul_of_nonneg_left hKsq hA)
    _ = _ := by ring

end AHVR.PrimeReconstruction

namespace AHVR

open Filter PrimeReconstruction
open scoped Topology CompactlySupported

/-- A primitive character's sharp-cutoff statistic recovers the zero divisor
from AHVR, a truncated explicit formula, and multiplicity-weighted zero counts. -/
theorem zeroCountingMeasure_from_primePowers_of_explicitFormula_and_zeroCounts
    (hAHVR : ArithmeticHilbertVectorResolvent) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hFormula : TruncatedCharacterExplicitFormula χ) (hCounts : CharacterDyadicZeroCount χ)
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  have hGRH := textbookGRH_of_arithmeticHilbertVectorResolvent hAHVR
  exact zeroCountingMeasure_from_primePowers_of_characterPNT χ hp w
    (rawCharacterEstimate_of_truncatedExplicitFormula hGRH χ hFormula
      (reciprocalZeroBound_of_dyadicCount hGRH χ hCounts)) f

end AHVR
