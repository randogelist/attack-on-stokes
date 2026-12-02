import AHVRPrimeZeroSum
import DirichletPrimitiveZeros

/-! Dyadic zero counts bound the reciprocal mass of a character's zeros. -/

noncomputable section

open scoped BigOperators

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- The zero sum which is subtracted in the explicit formula for the
centered Chebyshev function. -/
def truncatedLZeroSum (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (x : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (x : ℂ) ^ ρ / ρ

theorem norm_truncatedLZeroSum_le_of_re
    (χ : DirichletCharacter ℂ q) {x : ℝ} {Z : Finset ℂ}
    (hline : ∀ ρ ∈ Z, ρ.re = 1 / 2) (hx : 0 < x) :
    ‖truncatedLZeroSum χ Z x‖ ≤ x ^ (1 / 2 : ℝ) *
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖ := by
  classical
  unfold truncatedLZeroSum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ρ hρ
  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx, hline ρ hρ]
  exact le_of_eq (by ring)

/-- All distinct nontrivial zeros up to the indicated absolute height. -/
def IsTruncatedLZeroSet (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ, ρ ∈ Z ↔ CayleyGRHClosure.DirichletNontrivialZero χ ρ ∧ |ρ.im| ≤ T

/-- Reciprocal mass of all nontrivial zeros up to height T, with multiplicity. -/
def CharacterReciprocalZeroBound (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsTruncatedLZeroSet χ T Z →
    (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖) ≤ M * (1 + Real.log T) ^ 2

/-- Counts L-function zeros by absolute imaginary part, including multiplicity.
The constants may depend on the character. -/
def CharacterDyadicZeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (T : ℝ) (Z : Finset ℂ), IsTruncatedLZeroSet χ T Z →
    (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 1), (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ B ∧
    ∀ j : ℕ, (∑ ρ ∈ Z.filter (fun ρ => (2 : ℝ)^j < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ)^(j+1)),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤ A * ((j : ℝ) + 1) * (2 : ℝ)^j

theorem reciprocalZeroBound_of_criticalLine {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hline : CayleyGRHClosure.DirichletRiemannHypothesis χ)
    (hCounts : CharacterDyadicZeroCount χ) : CharacterReciprocalZeroBound χ := by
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
  have hFiniteLine (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1 / 2 :=
    hline ρ ((hZ ρ).mp hρ).1
  have hband := dyadic_zero_reciprocal_bound Z (fun ρ => ρ)
    (analyticOrderNatAt χ.LFunction) K A B 0 hA hFiniteLine hlo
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

theorem reciprocalZeroBound_of_dyadicCount {q : ℕ} [NeZero q]
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) (hCounts : CharacterDyadicZeroCount χ) :
    CharacterReciprocalZeroBound χ :=
  reciprocalZeroBound_of_criticalLine χ (hGRH q χ) hCounts

end AHVR.PrimeReconstruction
