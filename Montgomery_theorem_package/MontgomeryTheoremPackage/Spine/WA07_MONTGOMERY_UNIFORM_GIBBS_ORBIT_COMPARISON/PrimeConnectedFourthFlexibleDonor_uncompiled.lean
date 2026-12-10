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

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
