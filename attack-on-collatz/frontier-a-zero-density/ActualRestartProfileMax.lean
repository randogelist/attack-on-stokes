import ActualRestartProfileMass

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Actual finite maximum and the proved split -/

def maxPrefix (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (maxPrefix N k) (layerMass N k)

def layerMax (N : ℕ) : ℝ := maxPrefix N (K N)

theorem maxPrefix_nonneg (N k : ℕ) : 0 ≤ maxPrefix N k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem layer_le_maxPrefix (N k : ℕ) :
    ∀ i : ℕ, i < k → layerMass N i ≤ maxPrefix N k := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      by_cases hik : i = k
      · subst i
        exact le_max_right _ _
      · exact (ih i (by omega)).trans (le_max_left _ _)

theorem maxPrefix_le_bad (N k : ℕ) :
    maxPrefix N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  induction k with
  | zero => exact DaggerMazur.density_nonneg _ _
  | succ k ih => exact max_le ih (LAYER_MASS_LE_BAD N k)

theorem LAYER_MAX_NONNEG (N : ℕ) : 0 ≤ layerMax N :=
  maxPrefix_nonneg N (K N)

theorem LAYER_MAX_LE_BAD (N : ℕ) :
    layerMax N ≤ CollatzHypothesisDischarge.actualBadMass N :=
  maxPrefix_le_bad N (K N)

theorem LAYER_LE_MAX (N k : ℕ) : layerMass N k ≤ layerMax N := by
  by_cases hk : k < K N
  · exact layer_le_maxPrefix N (K N) k hk
  · rw [LAYER_MASS_ZERO_AFTER_K N k (by omega)]
    exact LAYER_MAX_NONNEG N

theorem maxPrefix_le_of (N k : ℕ) (t : ℝ) :
    0 ≤ t → (∀ i : ℕ, i < k → layerMass N i ≤ t) → maxPrefix N k ≤ t := by
  induction k with
  | zero => intro h0 _; exact h0
  | succ k ih =>
      intro h0 hLayers
      exact max_le (ih h0 (fun i hi => hLayers i (by omega)))
        (hLayers k (Nat.lt_succ_self k))

/-- Exact maximum property, with value zero on an empty prefix. -/
theorem LAYER_MAX_LE_IFF (N : ℕ) (t : ℝ) :
    layerMax N ≤ t ↔ 0 ≤ t ∧ ∀ k : ℕ, k < K N → layerMass N k ≤ t := by
  constructor
  · intro h
    refine ⟨(LAYER_MAX_NONNEG N).trans h, ?_⟩
    intro k _hk
    exact (LAYER_LE_MAX N k).trans h
  · rintro ⟨h0, hLayers⟩
    exact maxPrefix_le_of N (K N) t h0 hLayers

theorem ABSORBED_ADD_BOUND (N k M : ℕ) :
    absorbedMass N (k + M) ≤ absorbedMass N k + (M : ℝ) * layerMax N := by
  induction M with
  | zero => simp
  | succ M ih =>
      calc
        absorbedMass N (k + (M + 1)) =
            absorbedMass N (k + M) + layerMass N (k + M) := by
          rw [Nat.add_succ, ABSORBED_MASS_STEP]
        _ ≤ (absorbedMass N k + (M : ℝ) * layerMax N) + layerMax N :=
          add_le_add ih (LAYER_LE_MAX N (k + M))
        _ = absorbedMass N k + ((M + 1 : ℕ) : ℝ) * layerMax N := by
          push_cast; ring

/-- The layer split is derived for every N and M, including empty cutoffs. -/
theorem ACTUAL_LAYER_SPLIT (N M : ℕ) :
    CollatzHypothesisDischarge.actualBadMass N ≤
      (M : ℝ) * layerMax N + absorbedMass N (K N - M) := by
  have hCover : K N ≤ (K N - M) + M := by omega
  have hBound := ABSORBED_ADD_BOUND N (K N - M) M
  rw [ABSORBED_MASS_SATURATES N _ hCover] at hBound
  linarith

/-- Canonical actual profile. There is no structural or mass-binding parameter. -/
def actualProfile : RestartMassProfile where
  bad := CollatzHypothesisDischarge.actualBadMass
  layerMax := layerMax
  reverseMass := fun N M => absorbedMass N (K N - M)
  layer_split := fun N M _ => ACTUAL_LAYER_SPLIT N M

theorem ACTUAL_BAD_MASS_BINDING :
    CollatzHypothesisDischarge.ActualBadMassBinding actualProfile := by
  intro N
  rfl

theorem ACTUAL_PROFILE_LAYERMAX (N : ℕ) :
    actualProfile.layerMax N = layerMax N := rfl

theorem ACTUAL_PROFILE_REVERSE_MASS (N M : ℕ) :
    actualProfile.reverseMass N M = absorbedMass N (K N - M) := rfl

/-- The local failure-layer difference identity concerns actual restart masses. -/
theorem ACTUAL_LAYER_AS_DIFFERENCE (N k : ℕ) :
    layerMass N k = absorbedMass N (k + 1) - absorbedMass N k := by
  rw [ABSORBED_MASS_STEP]
  ring

/-- The finite Abel formula specializes to the actual arithmetic layer profile. -/
theorem ACTUAL_DISCRETE_PARTIAL_INTEGRATION (N : ℕ) (z : ℝ) :
    (∑ k ∈ Finset.range (K N), z ^ k * layerMass N k) =
      z ^ K N * CollatzHypothesisDischarge.actualBadMass N +
        (1 - z) * (∑ k ∈ Finset.range (K N), z ^ k * absorbedMass N (k + 1)) := by
  have h := DISCRETE_PARTIAL_INTEGRATION (absorbedMass N) z (K N)
  simp only [← ACTUAL_LAYER_AS_DIFFERENCE,
    ABSORBED_MASS_SATURATES N (K N) (le_refl _), ABSORBED_MASS_ZERO,
    sub_zero] at h
  exact h

end CollatzActualProfile
