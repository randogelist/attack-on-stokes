import ActualRestartProfileCore

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Exact minimal superlogarithmic depth cutoff -/

theorem pow_mono_base_nat {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

theorem pow_mono_exp_nat {a m n : ℕ}
    (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have hs : n = m + (n - m) := by omega
  rw [hs, pow_add]
  have hp : 0 < a ^ (n - m) := pow_pos (by omega) _
  have hone : 1 ≤ a ^ (n - m) := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a ^ m) hone

theorem index_lt_two_pow (n : ℕ) : n < (2 : ℕ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by omega) _
      omega

def tower (k : ℕ) : ℕ := 2 ^ (2 ^ k)

theorem index_lt_tower (n : ℕ) : n < tower n := by
  have h := index_lt_two_pow n
  exact lt_of_lt_of_le h (pow_mono_exp_nat (by omega) (Nat.le_of_lt h))

/-- The exact cutoff from the source: min {k : N < 2^(2^k)}. -/
def K (N : ℕ) : ℕ := Nat.find (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩)

theorem K_SPEC (N : ℕ) : N < tower (K N) :=
  Nat.find_spec (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩)

theorem K_MINIMAL {N k : ℕ} (hk : k < K N) : tower k ≤ N := by
  have h := Nat.find_min
    (show ∃ k, N < tower k from ⟨N, index_lt_tower N⟩) hk
  omega

theorem FAILURE_LAYER_LOWER_BAND {k n : ℕ} (h : failureLayer k n) :
    tower k ≤ n := by
  rcases h with ⟨r, hr, hf⟩
  have hband := (CollatzDagger.fibre_band hr hf).1
  have hr2 : 2 ≤ r := by have := hr.1; omega
  exact (pow_mono_base_nat hr2 (2 ^ k)).trans hband

/-- The orbit minimum is for the same ordinary map as the closure theorem. -/
theorem ACTUAL_MINIMUM_LE_ITERATE (n t : ℕ) :
    CollatzDagger.orbitMin n ≤ iterate C t n :=
  CollatzDagger.orbitMin_le_of_hit ⟨t, ITER_EQ t n⟩

/-- Arithmetic entry point for the logarithmic-block tail proof. -/
theorem FAILURE_LAYER_MINIMUM_BOUND {k n : ℕ} (h : failureLayer k n) :
    n < (2 * CollatzDagger.orbitMin n) ^ (2 ^ (k + 1)) := by
  rcases h with ⟨r, hr, hf⟩
  have hBand := (CollatzDagger.fibre_band hr hf).2
  have hRoot := CollatzDagger.terminal_lt_orbitMin_sq hr hf
  have hCoeff : 4 * r ≤ 4 * (CollatzDagger.orbitMin n) ^ 2 :=
    Nat.mul_le_mul_left 4 (Nat.le_of_lt hRoot)
  have hPower := pow_mono_base_nat hCoeff (2 ^ k)
  have hExp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [pow_succ, Nat.mul_comm]
  have hIdentity : (4 * (CollatzDagger.orbitMin n) ^ 2) ^ (2 ^ k) =
      (2 * CollatzDagger.orbitMin n) ^ (2 ^ (k + 1)) := by
    rw [hExp, pow_mul]
    congr 1
    ring
  have hStrict : n < 4 * n := by have := hf.1; omega
  exact lt_of_lt_of_le hStrict (hBand.trans (hPower.trans (le_of_eq hIdentity)))

theorem EARLY_FAILURE_MINIMUM_BOUND {k n : ℕ} (h : absorbed k n) :
    n < (2 * CollatzDagger.orbitMin n) ^ (2 ^ k) := by
  rcases h with ⟨i, hi, hLayer⟩
  have hBound := FAILURE_LAYER_MINIMUM_BOUND hLayer
  have hExp : (2 : ℕ) ^ (i + 1) ≤ 2 ^ k :=
    pow_mono_exp_nat (by omega) (by omega)
  have hMin : 0 < CollatzDagger.orbitMin n :=
    CollatzDagger.orbitMin_pos (FAILURE_LAYER_BAD hLayer).1
  have hBase : 1 ≤ 2 * CollatzDagger.orbitMin n := by omega
  exact lt_of_lt_of_le hBound (pow_mono_exp_nat hBase hExp)

theorem FAILURE_DEPTH_LT_K {N k n : ℕ}
    (hn : n ≤ N) (hLayer : failureLayer k n) : k < K N := by
  by_contra hk
  have hKk : K N ≤ k := by omega
  have hExp : (2 : ℕ) ^ K N ≤ 2 ^ k :=
    pow_mono_exp_nat (by omega) hKk
  have hTower : tower (K N) ≤ tower k :=
    pow_mono_exp_nat (by omega) hExp
  have hBand := FAILURE_LAYER_LOWER_BAND hLayer
  have hCut := K_SPEC N
  omega

/-- On the inclusive prefix n <= N, all bad mass has failed by attempt K(N). -/
theorem BAD_IFF_ABSORBED_CUTOFF {N k n : ℕ}
    (hK : K N ≤ k) (hn : n ≤ N) :
    CollatzHypothesisDischarge.Bad n ↔ absorbed k n := by
  constructor
  · intro hBad
    rcases (BAD_IFF_EXISTS_FAILURE_LAYER n).1 hBad with ⟨i, hi⟩
    exact ⟨i, lt_of_lt_of_le (FAILURE_DEPTH_LT_K hn hi) hK, hi⟩
  · exact ABSORBED_BAD

theorem NO_LAYER_AFTER_K {N k n : ℕ}
    (hK : K N ≤ k) (hn : n ≤ N) : ¬ failureLayer k n := by
  intro hLayer
  have := FAILURE_DEPTH_LT_K hn hLayer
  omega

/-! ## Finite original-source harmonic masses -/

theorem density_congr_on_prefix (F G : ℕ → Prop) (N : ℕ)
    (h : ∀ n : ℕ, n ≤ N → (F n ↔ G n)) :
    DaggerMazur.density F (N + 1) = DaggerMazur.density G (N + 1) := by
  classical
  unfold DaggerMazur.density
  congr 1
  unfold DaggerMazur.mass
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n ≤ N := by have := Finset.mem_range.mp hn; omega
  simp only [h n hnN]

theorem density_disjoint_union (F G : ℕ → Prop) (X : ℕ)
    (hDisj : ∀ n, F n → ¬ G n) :
    DaggerMazur.density (fun n => F n ∨ G n) X =
      DaggerMazur.density F X + DaggerMazur.density G X := by
  classical
  have hm : DaggerMazur.mass (fun n => F n ∨ G n) X =
      DaggerMazur.mass F X + DaggerMazur.mass G X := by
    unfold DaggerMazur.mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hf : F n
    · have hg : ¬ G n := hDisj n hf
      simp [hf, hg]
    · by_cases hg : G n
      · simp [hf, hg]
      · simp [hf, hg]
  unfold DaggerMazur.density
  rw [hm, add_div]

theorem density_mono (F G : ℕ → Prop) (X : ℕ)
    (hFG : ∀ n, F n → G n) :
    DaggerMazur.density F X ≤ DaggerMazur.density G X := by
  exact div_le_div_of_nonneg_right
    (DaggerMazur.mass_mono_set hFG X) (DaggerMazur.H_nonneg X)

def layerMass (N k : ℕ) : ℝ :=
  DaggerMazur.density (failureLayer k) (N + 1)

def absorbedMass (N k : ℕ) : ℝ :=
  DaggerMazur.density (absorbed k) (N + 1)

theorem LAYER_MASS_NONNEG (N k : ℕ) : 0 ≤ layerMass N k :=
  DaggerMazur.density_nonneg _ _

theorem ABSORBED_MASS_NONNEG (N k : ℕ) : 0 ≤ absorbedMass N k :=
  DaggerMazur.density_nonneg _ _

theorem LAYER_MASS_LE_BAD (N k : ℕ) :
    layerMass N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  exact density_mono _ _ _ (fun _ h => FAILURE_LAYER_BAD h)

theorem ABSORBED_MASS_LE_BAD (N k : ℕ) :
    absorbedMass N k ≤ CollatzHypothesisDischarge.actualBadMass N := by
  exact density_mono _ _ _ (fun _ h => ABSORBED_BAD h)

theorem ABSORBED_MASS_ZERO (N : ℕ) : absorbedMass N 0 = 0 := by
  classical
  simp [absorbedMass, absorbed, DaggerMazur.density, DaggerMazur.mass]

theorem ABSORBED_MASS_STEP (N k : ℕ) :
    absorbedMass N (k + 1) = absorbedMass N k + layerMass N k := by
  calc
    absorbedMass N (k + 1) =
        DaggerMazur.density (fun n => absorbed k n ∨ failureLayer k n) (N + 1) :=
      density_congr_on_prefix _ _ N (fun n _ => ABSORBED_SUCC k n)
    _ = absorbedMass N k + layerMass N k :=
      density_disjoint_union _ _ _ (ABSORBED_LAYER_DISJOINT k)

theorem ABSORBED_MASS_EQ_SUM (N k : ℕ) :
    absorbedMass N k = ∑ i ∈ Finset.range k, layerMass N i := by
  induction k with
  | zero => simp [ABSORBED_MASS_ZERO]
  | succ k ih => rw [ABSORBED_MASS_STEP, ih, Finset.sum_range_succ]

theorem ABSORBED_MASS_SATURATES (N k : ℕ) (hK : K N ≤ k) :
    absorbedMass N k = CollatzHypothesisDischarge.actualBadMass N := by
  exact density_congr_on_prefix _ _ N
    (fun _ hn => (BAD_IFF_ABSORBED_CUTOFF hK hn).symm)

theorem ACTUAL_BAD_MASS_EQ_LAYER_SUM (N : ℕ) :
    CollatzHypothesisDischarge.actualBadMass N =
      ∑ k ∈ Finset.range (K N), layerMass N k := by
  exact (ABSORBED_MASS_SATURATES N (K N) (le_refl _)).symm.trans
    (ABSORBED_MASS_EQ_SUM N (K N))

theorem LAYER_MASS_ZERO_AFTER_K (N k : ℕ) (hK : K N ≤ k) :
    layerMass N k = 0 := by
  calc
    layerMass N k = DaggerMazur.density (fun _ => False) (N + 1) := by
      apply density_congr_on_prefix
      intro n hn
      exact iff_false_intro (NO_LAYER_AFTER_K hK hn)
    _ = 0 := DaggerMazur.density_false _

end CollatzActualProfile
