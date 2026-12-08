import AttackOnCollatz.AHVRSupportPairDefect

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Optional strong minimum-basin provider

The direct pair-purity closure was initially stated with separate positive-density
inputs for the good basin and a hypothetical bad basin. This module records a
stronger optional route that supplies both from positive density of every fixed
point of the `orbitMinimum` projection.

This all-minimum-basin statement is deliberately not identified with Mazur's
published fixed-target theorem: the published theorem assumes that the target
is not divisible by three, while an arbitrary orbit minimum need not satisfy
that restriction. The literature-aligned interface is provided separately by
`AHVRSupportMazurPublished.lean`. No inhabitant is declared here.
-/

/-- The orbit minimum is idempotent: taking the minimum again changes nothing. -/
theorem orbitMinimum_idempotent (n : ℕ) :
    orbitMinimum (orbitMinimum n) = orbitMinimum n := by
  apply le_antisymm
  · simpa [iterate] using orbitMinimum_le_iterate 0 (orbitMinimum n)
  · obtain ⟨t, ht⟩ := orbitMinimum_attained n
    have htail := orbitMinimum_le_tail t n
    rw [ht] at htail
    exact htail

/-- Monotonicity of the uniform integer mean on the literal finite start set. -/
theorem integerMean_mono (X : ℕ) (f g : ℕ → ℝ)
    (h : ∀ n ∈ starts X, f n ≤ g n) :
    integerMean X f ≤ integerMean X g := by
  unfold integerMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-- Strong density statement for every positive orbit-minimum basin.
The target `a` is required to be fixed by `orbitMinimum`, so the mass below is
the actual basin of one orbit-minimum component. -/
def MazurMinimumBasinDensity : Prop :=
  ∀ a : ℕ, 0 < a → orbitMinimum a = a →
    ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X → δ ≤ integerMinimumMass X a

/-- The strong minimum-basin theorem supplies positive density of the good
basin `orbitMinimum = 1`. -/
theorem mazurGoodDensityGap_of_minimumBasin
    (hMazur : MazurMinimumBasinDensity) :
    MazurGoodDensityGap := by
  have hOneFixed : orbitMinimum 1 = 1 :=
    (orbitMinimum_eq_one_iff_reaches_one (by norm_num : 0 < (1 : ℕ))).mpr
      ⟨0, rfl⟩
  obtain ⟨γ, hγ, X₀, hX₀⟩ :=
    hMazur 1 (by norm_num) hOneFixed
  refine ⟨γ, hγ, X₀, ?_⟩
  intro X hX
  have hmass := hX₀ X hX
  simpa [integerGoodMass, integerMinimumMass,
    goodMinimumIndicator] using hmass

/-- The same strong minimum-basin theorem supplies the eventual bad-density gap
from any hypothetical counterexample. -/
theorem mazurBadDensityGap_of_minimumBasin
    (hMazur : MazurMinimumBasinDensity) :
    MazurBadDensityGap := by
  intro hNotCollatz
  unfold OrbitMinimumCollatz at hNotCollatz
  push_neg at hNotCollatz
  obtain ⟨n, hn, hbad⟩ := hNotCollatz
  let a : ℕ := orbitMinimum n
  have haPos : 0 < a := by
    dsimp [a]
    exact orbitMinimum_pos_of_pos hn
  have haFixed : orbitMinimum a = a := by
    dsimp [a]
    exact orbitMinimum_idempotent n
  have haBad : a ≠ 1 := by
    simpa [a] using hbad
  obtain ⟨δ, hδ, X₀, hX₀⟩ := hMazur a haPos haFixed
  refine ⟨δ, hδ, X₀, ?_⟩
  intro X hX
  calc
    δ ≤ integerMinimumMass X a := hX₀ X hX
    _ ≤ integerBadMass X := by
      unfold integerMinimumMass integerBadMass
      apply integerMean_mono
      intro m hm
      by_cases hma : orbitMinimum m = a
      · have hmOne : orbitMinimum m ≠ 1 := by
          intro hm1
          apply haBad
          calc
            a = orbitMinimum m := hma.symm
            _ = 1 := hm1
        simp [hma, badMinimumIndicator, hmOne]
      · by_cases hmOne : orbitMinimum m = 1
        · simp [hma, badMinimumIndicator, hmOne]
        · simp [hma, badMinimumIndicator, hmOne]

/-- Strong-provider direct pair-defect H2 closure. -/
theorem AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (hMazur : MazurMinimumBasinDensity)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    OrbitMinimumCollatz :=
  AHVRPNT_MAZUR_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (mazurGoodDensityGap_of_minimumBasin hMazur)
    (mazurBadDensityGap_of_minimumBasin hMazur)
    hVariance hH2

/-- Strong-provider exact equivalence between Collatz and vanishing prime-pair
mismatch. -/
theorem AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (hMazur : MazurMinimumBasinDensity)
    (hVariance : FixedWindowVarianceRate) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairDefectZero :=
  AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (mazurGoodDensityGap_of_minimumBasin hMazur)
    (mazurBadDensityGap_of_minimumBasin hMazur)
    hVariance

/-- Strong-provider exact equivalence between Collatz and prime-pair purity. -/
theorem AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_IFF_PAIR_PURITY
    (hMazur : MazurMinimumBasinDensity)
    (hVariance : FixedWindowVarianceRate) :
    OrbitMinimumCollatz ↔ PrimeMinimumPairPurity :=
  AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_PURITY
    (mazurGoodDensityGap_of_minimumBasin hMazur)
    (mazurBadDensityGap_of_minimumBasin hMazur)
    hVariance

end AttackOnCollatz
