import AHVRPrimeIdentification
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! A Poisson kernel at width `T` bounds the total multiplicity of zeros
with ordinates in `[-T,T]` using one value of the completed response. -/

noncomputable section

namespace AHVR.PrimeReconstruction

/-- Every finite set of ordinates in the indicated interval has total
multiplicity at most twice its half-width times the real part of the response
at the positive real abscissa `1 / 2 + T`. -/
theorem finite_zero_count_le_wide_response {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}
    (w : CharacterWitness χ ι γ) (Z : Finset ℝ) {T : ℝ} (hT : 0 < T)
    (hZ : ∀ t ∈ Z, |t| ≤ T) :
    (∑ t ∈ Z, (multiplicity χ t : ℝ)) ≤ 2 * T * (characterResponse χ (chart T 0)).re := by
  classical
  let k (t : ℝ) := (2 * T) * (T / (t ^ 2 + T ^ 2))
  have hk (t : ℝ) : 0 ≤ k t := by
    dsimp [k]
    positivity
  have hon (t : ℝ) (ht : |t| ≤ T) : 1 ≤ k t := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp ht
    have hsq : t ^ 2 ≤ T ^ 2 := sq_le_sq' hlo hhi
    have hd : 0 < t ^ 2 + T ^ 2 := by positivity
    change 1 ≤ (2 * T) * (T / (t ^ 2 + T ^ 2))
    rw [← mul_div_assoc, le_div_iff₀ hd]
    linarith
  have hsum : HasSum (fun i => k (γ i)) (2 * T * (characterResponse χ (chart T 0)).re) := by
    simpa only [k, zero_sub, neg_sq] using
      ((poissonIdentity_of_characterWitness w 0 T hT).mul_left (2 * T))
  have hfiber (t : ℝ) : (∑' i : γ ⁻¹' {t}, k (γ i)) = (multiplicity χ t : ℝ) * k t := by
    rw [multiplicity_eq_spectral_fiber w t, ← tsum_mul_right]
    refine (tsum_subtype (γ ⁻¹' {t}) (fun i => k (γ i))).trans ?_
    apply tsum_congr
    intro i
    by_cases hi : γ i = t
    · simp [Set.indicator, hi] <;> exact congrArg k hi
    · simp [Set.indicator, hi]
  have hm : HasSum (fun t => (multiplicity χ t : ℝ) * k t)
      (2 * T * (characterResponse χ (chart T 0)).re) :=
    (hsum.tsum_fiberwise γ).congr_fun (fun t => (hfiber t).symm)
  calc
    _ ≤ ∑ t ∈ Z, (multiplicity χ t : ℝ) * k t := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hon t (hZ t ht))
        (Nat.cast_nonneg (multiplicity χ t) : (0 : ℝ) ≤ multiplicity χ t)
    _ ≤ _ := sum_le_hasSum Z (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hk t)) hm

end AHVR.PrimeReconstruction
