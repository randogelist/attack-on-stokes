import AHVRPrimeExplicitFormula
import AHVRPrimeOrderTransfer
import AHVRPrimeRealResponse
import AHVRPrimeWideKernel

/-! Count the zeros in a height band using a single Poisson kernel at a real point.
Increasing the width permits a bound from the real-axis Gamma and Euler factors. -/

noncomputable section

namespace AHVR.PrimeReconstruction

private theorem count_le_real_response {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {ι : Type} {γ : ι → ℝ}
    (w : CharacterWitness χ ι γ) (Z : Finset ℂ) {T : ℝ} (hT : 0 < T)
    (hline : ∀ ρ ∈ Z, ρ.re = 1 / 2) (hheight : ∀ ρ ∈ Z, |ρ.im| ≤ T) :
    (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      2 * T * (characterResponse χ (chart T 0)).re := by
  classical
  have hinj : Set.InjOn Complex.im (↑Z : Set ℂ) := by
    intro x hx y hy hxy
    exact Complex.ext ((hline x hx).trans (hline y hy).symm) hxy
  have hs : (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ)) =
      ∑ t ∈ Z.image Complex.im, (multiplicity χ t : ℝ) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun ρ hρ => by rw [lFunction_order_eq_multiplicity χ hp (hline ρ hρ)])
  rw [hs]
  apply finite_zero_count_le_wide_response w _ hT
  intro t ht
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
  exact hheight ρ hρ

/-- AHVR supplies the dyadic zero count for each primitive character, with its
ordinary Dirichlet L-function zeros counted at their analytic multiplicities. -/
theorem characterDyadicZeroCount_of_ahvr (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    CharacterDyadicZeroCount χ := by
  classical
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  have hGRH := textbookGRH_of_arithmeticHilbertVectorResolvent hAHVR
  obtain ⟨C, hC, hresponse⟩ := characterResponse_real_axis_upper χ hp
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let A := 4 * C * (1 + Real.log 2)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith)
  refine ⟨A, A, hA, hA, ?_⟩
  intro T Z hZ
  have lineAt (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1 / 2 := hGRH q χ ρ ((hZ ρ).mp hρ).1
  constructor
  · have hcount := count_le_real_response χ hp w (Z.filter (fun ρ => |ρ.im| ≤ 1))
        (T := 2) (by norm_num) (fun ρ hρ => lineAt ρ (Finset.mem_filter.mp hρ).1)
        (fun _ hρ => (Finset.mem_filter.mp hρ).2.trans (by norm_num : (1 : ℝ) ≤ 2))
    calc
      _ ≤ _ := hcount
      _ ≤ 2 * 2 * (C * (1 + Real.log 2)) := mul_le_mul_of_nonneg_left (hresponse 2 le_rfl) (by norm_num)
      _ = A := by dsimp [A]; ring
  · intro j
    let t : ℝ := (2 : ℝ)^(j+1)
    have htwo : 2 ≤ t := by
      change 2 ≤ (2 : ℝ)^(j+1)
      rw [pow_succ]
      have hj : (1 : ℝ) ≤ (2 : ℝ)^j := by
        simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) ≤ 2) j
      linarith
    have ht : 0 < t := by linarith
    have hcount := count_le_real_response χ hp w
      (Z.filter (fun ρ => (2 : ℝ)^j < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ)^(j+1)))
      ht (fun ρ hρ => lineAt ρ (Finset.mem_filter.mp hρ).1)
      (fun _ hρ => (Finset.mem_filter.mp hρ).2.2)
    have hlog : 1 + Real.log t ≤ (1 + Real.log 2) * ((j : ℝ) + 1) := by
      change 1 + Real.log ((2 : ℝ)^(j+1)) ≤ _
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    calc
      _ ≤ _ := hcount
      _ ≤ 2 * t * (C * (1 + Real.log t)) :=
        mul_le_mul_of_nonneg_left (hresponse t htwo) (by positivity)
      _ ≤ 2 * t * (C * ((1 + Real.log 2) * ((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hC) (by positivity)
      _ = A * ((j : ℝ) + 1) * (2 : ℝ)^j := by
        change 2 * (2 : ℝ)^(j+1) * _ = 4 * C * (1 + Real.log 2) * _ * _
        rw [pow_succ]
        ring

end AHVR.PrimeReconstruction

namespace AHVR

open Filter PrimeReconstruction
open scoped Topology CompactlySupported

theorem zeroCountingMeasure_from_primePowers_of_explicitFormula
    (hAHVR : ArithmeticHilbertVectorResolvent) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hFormula : TruncatedCharacterExplicitFormula χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) :=
  zeroCountingMeasure_from_primePowers_of_explicitFormula_and_zeroCounts hAHVR χ hp
    hFormula (characterDyadicZeroCount_of_ahvr hAHVR χ hp) f

end AHVR
