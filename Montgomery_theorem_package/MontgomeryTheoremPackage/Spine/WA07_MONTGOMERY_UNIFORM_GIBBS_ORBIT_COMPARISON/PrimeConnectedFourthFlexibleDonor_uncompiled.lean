import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedFourthDonor_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Optimized actual-prime connected-fourth donor.

The logarithmic threshold four is the local-reproduction boundary.  Any
positive reserve delta is sufficient when the compact-Gevrey transport is
replaced by a sufficiently high fixed-order positive bandlimited
sinc/B-spline kernel.
-/
def PrimeConnectedFourthFlexibleLogSavingAt (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℝ, 0 < X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∀ ℓ : ℕ, 1 ≤ ℓ →
              X ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
              (ℓ : ℝ) ≤ C₀ * X / Real.log (Real.log X) →
              primeWindowFourthCumulantPos X ℓ ≤
                C * X * (ℓ : ℝ) /
                  (primeFourthLogWeight X ℓ) ^ (4 + δ)

/-- Minimal fixed-power actual-prime donor: some positive reserve above four. -/
def PrimeConnectedFourthFlexibleLogSaving : Prop :=
  ∃ δ : ℝ, PrimeConnectedFourthFlexibleLogSavingAt δ

/--
The older 5+delta donor is a stronger convenient specialization of the
optimized 4+delta donor.
-/
theorem primeConnectedFourthLogSaving_implies_flexible
    (h : PrimeConnectedFourthLogSaving) :
    PrimeConnectedFourthFlexibleLogSaving := by
  rcases h with ⟨δ, hδ, h⟩
  refine ⟨1 + δ, ?_⟩
  refine ⟨by linarith, ?_⟩
  intro C₀ hC₀
  obtain ⟨C, hC, X₀, hX₀, hbound⟩ := h C₀ hC₀
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro X hX ℓ hℓ hlow hupp
  have hb := hbound X hX ℓ hℓ hlow hupp
  simpa [add_assoc, add_comm, add_left_comm] using hb

/-- The protected logarithmic weight is always at least one. -/
theorem primeFourthLogWeight_one_le (X : ℝ) (ℓ : ℕ) :
    1 ≤ primeFourthLogWeight X ℓ := by
  unfold primeFourthLogWeight
  exact le_max_left _ _

/--
A donor with reserve delta supplies every smaller positive reserve delta'.
This lets theoremic transport spend part of the logarithmic saving.
-/
theorem primeFlexibleReserve_mono
    {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (h : PrimeConnectedFourthFlexibleLogSavingAt δ) :
    PrimeConnectedFourthFlexibleLogSavingAt δ' := by
  rcases h with ⟨hδ, h⟩
  refine ⟨hδ', ?_⟩
  intro C₀ hC₀
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := h C₀ hC₀
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro X hX ℓ hℓ hlow hupp
  have hold := hb X hX ℓ hℓ hlow hupp
  let L := primeFourthLogWeight X ℓ
  have hL : 1 ≤ L := by
    dsimp [L]
    exact primeFourthLogWeight_one_le X ℓ
  have hpow :
      L ^ (4 + δ') ≤ L ^ (4 + δ) := by
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hdenpos : 0 < L ^ (4 + δ') := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _
  have hdenpos' : 0 < L ^ (4 + δ) := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _
  have hnum : 0 ≤ C * X * (ℓ : ℝ) := by
    have hXpos : 0 < X := hX₀.trans_le hX
    positivity
  exact hold.trans
    (div_le_div_of_nonneg_left hnum hdenpos hpow)

/--
Existential form: once one positive reserve exists, any prescribed smaller
positive reserve below it is available without a new research input.
-/
theorem primeFlexible_exists_smaller
    (h : PrimeConnectedFourthFlexibleLogSaving)
    {δ' : ℝ} (hδ' : 0 < δ')
    (hbelow : ∃ δ : ℝ,
      PrimeConnectedFourthFlexibleLogSavingAt δ ∧ δ' ≤ δ) :
    PrimeConnectedFourthFlexibleLogSavingAt δ' := by
  rcases hbelow with ⟨δ, hδ, hle⟩
  exact primeFlexibleReserve_mono hδ' hle hδ

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
