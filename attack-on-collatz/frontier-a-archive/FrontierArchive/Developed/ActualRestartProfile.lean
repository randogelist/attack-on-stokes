import FrontierArchive.Profile.HypothesisDischarge
import FrontierArchive.Developed.Dagger.Partition

set_option autoImplicit false

/-!
# Canonical actual Collatz restart profile

The restart, terminal roots, and uniqueness results are inherited from the
arithmetic Dagger construction. Its ordinary map is explicitly identified
with the map used by HypothesisDischarge and BrutalChain.

All masses below use the original harmonic weights on positive n <= N.
The exact cutoff is the least K with N < 2^(2^K). No numerical profile is
assumed, and the layer-splitting field is derived from the actual partition.

This is a noncomputable mathematical profile: deciding failed first passage
is not provided by a bounded orbit calculation. No analytic smallness or
predecessor-density assertion is proved here. User compiler validation is
required for this new module.
-/

noncomputable section
open scoped BigOperators

namespace CollatzActualProfile

open CollatzBrutalChain CollatzFrontierBoundary

/-! ## Exact identification of the two retained ordinary dynamics -/

theorem STEP_EQ (n : ℕ) : JointCollatz.step n = C n := rfl

theorem ITER_EQ (k n : ℕ) : JointCollatz.iter k n = iterate C k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change JointCollatz.iter k (JointCollatz.step n) = iterate C k (C n)
      calc
        JointCollatz.iter k (JointCollatz.step n) =
            iterate C k (JointCollatz.step n) := ih (JointCollatz.step n)
        _ = iterate C k (C n) := by rw [STEP_EQ]

theorem GOOD_IFF_REACHES (n : ℕ) :
    CollatzHypothesisDischarge.Good n ↔ JointCollatz.Reaches n := by
  change (∃ k, iterate C k n = 1) ↔ (∃ k, JointCollatz.iter k n = 1)
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).trans hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (ITER_EQ k n).symm.trans hk⟩

theorem BAD_IFF_DAGGER_BAD (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ CollatzDagger.Bad n := by
  unfold CollatzHypothesisDischarge.Bad CollatzDagger.Bad
  rw [GOOD_IFF_REACHES]

theorem ACTUAL_RESTART_IS_ORBIT_POINT {n : ℕ}
    (hn : 0 < n) (hj : CollatzDagger.J n ≠ 0) :
    ∃ t, iterate C t n = CollatzDagger.J n := by
  rcases CollatzDagger.J_orbit hn hj with ⟨t, ht⟩
  exact ⟨t, (ITER_EQ t n).symm.trans ht⟩

theorem ACTUAL_RESTART_ARITHMETIC {n : ℕ}
    (hn : 1 < n) (hj : CollatzDagger.J n ≠ 0) :
    0 < CollatzDagger.J n ∧
    (CollatzDagger.J n) ^ 2 ≤ n ∧
    n < 4 * (CollatzDagger.J n) ^ 2 ∧
    CollatzDagger.J n < n :=
  CollatzDagger.successful_restart hn hj

/-! ## Actual disjoint failure layers -/

/-- k successful square-root restarts, followed by first failure. -/
def failureLayer (k n : ℕ) : Prop :=
  ∃ r : ℕ, CollatzDagger.isFailure r ∧ CollatzDagger.fibre r k n

/-- First failure on one of attempts 1,...,k. -/
def absorbed (k n : ℕ) : Prop := ∃ i : ℕ, i < k ∧ failureLayer i n

theorem FAILURE_LAYER_BAD {k n : ℕ} (h : failureLayer k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨r, hr, hf⟩
  exact (BAD_IFF_DAGGER_BAD n).2 (CollatzDagger.bad_of_fibre hr hf)

theorem BAD_IFF_EXISTS_FAILURE_LAYER (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ ∃ k, failureLayer k n := by
  constructor
  · intro hn
    rcases CollatzDagger.bad_has_terminal ((BAD_IFF_DAGGER_BAD n).1 hn) with
      ⟨k, r, hr, hf⟩
    exact ⟨k, r, hr, hf⟩
  · rintro ⟨k, hk⟩
    exact FAILURE_LAYER_BAD hk

theorem FAILURE_LAYER_UNIQUE {i j n : ℕ}
    (hi : failureLayer i n) (hj : failureLayer j n) : i = j := by
  rcases hi with ⟨r, hr, hir⟩
  rcases hj with ⟨s, hs, hjs⟩
  exact (CollatzDagger.terminal_unique hr hs hir.2 hjs.2).1

theorem ABSORBED_SUCC (k n : ℕ) :
    absorbed (k + 1) n ↔ absorbed k n ∨ failureLayer k n := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    by_cases hik : i = k
    · exact Or.inr (hik ▸ hLayer)
    · exact Or.inl ⟨i, by omega, hLayer⟩
  · rintro (⟨i, hi, hLayer⟩ | hLayer)
    · exact ⟨i, by omega, hLayer⟩
    · exact ⟨k, by omega, hLayer⟩

theorem ABSORBED_LAYER_DISJOINT (k n : ℕ) :
    absorbed k n → ¬ failureLayer k n := by
  rintro ⟨i, hi, hLayer⟩ hk
  have heq := FAILURE_LAYER_UNIQUE hLayer hk
  omega

theorem ABSORBED_BAD {k n : ℕ} (h : absorbed k n) :
    CollatzHypothesisDischarge.Bad n := by
  rcases h with ⟨i, _, hi⟩
  exact FAILURE_LAYER_BAD hi

theorem FAILURE_LAYER_KILLS {k n : ℕ} (h : failureLayer k n) :
    CollatzDagger.jiter (k + 1) n = 0 := by
  rcases h with ⟨r, hr, hf⟩
  rw [CollatzDagger.jiter_add, hf.2]
  change CollatzDagger.J r = 0
  exact hr.2

theorem KILLED_PERSISTS {i k n : ℕ} (hik : i ≤ k)
    (hi : CollatzDagger.jiter i n = 0) :
    CollatzDagger.jiter k n = 0 := by
  have hk : k = i + (k - i) := by omega
  rw [hk, CollatzDagger.jiter_add, hi, CollatzDagger.jiter_zero_start]

theorem KILLED_HAS_LAYER (k n : ℕ) (hn : 0 < n)
    (hk : CollatzDagger.jiter k n = 0) : absorbed k n := by
  induction k generalizing n with
  | zero =>
      change n = 0 at hk
      omega
  | succ k ih =>
      by_cases hj : CollatzDagger.J n = 0
      · have hn1 : 1 < n := by
          by_contra h
          have hnEq : n = 1 := by omega
          have hJone : CollatzDagger.J n = 1 :=
            (congrArg CollatzDagger.J hnEq).trans CollatzDagger.J_one
          omega
        have hb := CollatzDagger.bad_of_failure hn1 hj
        refine ⟨0, Nat.zero_lt_succ k, n, ?_, hn, rfl⟩
        exact ⟨CollatzDagger.bad_ge_five hb, hj⟩
      · have hjpos : 0 < CollatzDagger.J n := Nat.pos_of_ne_zero hj
        have htail : CollatzDagger.jiter k (CollatzDagger.J n) = 0 := hk
        rcases ih (CollatzDagger.J n) hjpos htail with ⟨i, hi, r, hr, hf⟩
        refine ⟨i + 1, by omega, r, hr, hn, ?_⟩
        exact hf.2

/-- Identifies the layer union with actual dagger absorption, not a surrogate. -/
theorem ABSORBED_IFF_JITER_ZERO (k n : ℕ) :
    absorbed k n ↔ 0 < n ∧ CollatzDagger.jiter k n = 0 := by
  constructor
  · rintro ⟨i, hi, hLayer⟩
    refine ⟨(FAILURE_LAYER_BAD hLayer).1, ?_⟩
    exact KILLED_PERSISTS (by omega) (FAILURE_LAYER_KILLS hLayer)
  · rintro ⟨hn, hk⟩
    exact KILLED_HAS_LAYER k n hn hk

/-! ## Exact minimal superlogarithmic depth cutoff -/

private theorem pow_mono_base_nat {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

private theorem pow_mono_exp_nat {a m n : ℕ}
    (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have hs : n = m + (n - m) := by omega
  rw [hs, pow_add]
  have hp : 0 < a ^ (n - m) := pow_pos (by omega) _
  have hone : 1 ≤ a ^ (n - m) := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a ^ m) hone

private theorem index_lt_two_pow (n : ℕ) : n < (2 : ℕ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by omega) _
      omega

def tower (k : ℕ) : ℕ := 2 ^ (2 ^ k)

private theorem index_lt_tower (n : ℕ) : n < tower n := by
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

private theorem density_congr_on_prefix (F G : ℕ → Prop) (N : ℕ)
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

private theorem density_disjoint_union (F G : ℕ → Prop) (X : ℕ)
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

private theorem density_mono (F G : ℕ → Prop) (X : ℕ)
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

/-! ## Actual finite maximum and the proved split -/

def maxPrefix (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (maxPrefix N k) (layerMass N k)

def layerMax (N : ℕ) : ℝ := maxPrefix N (K N)

private theorem maxPrefix_nonneg (N k : ℕ) : 0 ≤ maxPrefix N k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih => exact ih.trans (le_max_left _ _)

private theorem layer_le_maxPrefix (N k : ℕ) :
    ∀ i : ℕ, i < k → layerMass N i ≤ maxPrefix N k := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      intro i hi
      by_cases hik : i = k
      · subst i
        exact le_max_right _ _
      · exact (ih i (by omega)).trans (le_max_left _ _)

private theorem maxPrefix_le_bad (N k : ℕ) :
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

private theorem maxPrefix_le_of (N k : ℕ) (t : ℝ) :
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

/-! ## Final closure signatures without arbitrary p or hActual -/

def ActualFrontier : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ layerMax N < ε

def ActualFiniteTail (C₀ ρ B : ℝ) : Prop :=
  ∀ M N : ℕ, 3 ≤ M → 1 ≤ N →
    absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + B / DaggerMazur.H (N + 1)

theorem ACTUAL_PREDECESSOR_TO_GAP
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    MazurBadMassGap actualProfile :=
  CollatzHypothesisDischarge.MAZUR_GAP_FROM_ACTUAL_PREDECESSORS
    actualProfile ACTUAL_BAD_MASS_BINDING hPred

theorem ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
    actualProfile C₀ ρ B hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hFinite hFrontier hPred

theorem ACTUAL_ASYMPTOTIC_FRONTIER_PREDECESSOR_CLOSURE
    (C₀ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hEnv : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        absorbedMass N (K N - M) ≤ C₀ * ρ ^ M + ε)
    (hFrontier : ActualFrontier)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    Collatz := by
  exact CollatzHypothesisDischarge.ASYMPTOTIC_CLOSURE_WITH_SELECTOR_AND_GAP_DERIVED
    actualProfile C₀ ρ hρ0 hρ1 ACTUAL_BAD_MASS_BINDING hEnv hFrontier hPred

/-- The zero-profile converse is supplied without a density or tail input. -/
theorem ACTUAL_FRONTIER_OF_COLLATZ (hC : Collatz) : ActualFrontier := by
  have hBadZero : ∀ N : ℕ, CollatzHypothesisDischarge.actualBadMass N = 0 := by
    intro N
    calc
      CollatzHypothesisDischarge.actualBadMass N =
          DaggerMazur.density (fun _ => False) (N + 1) := by
        apply density_congr_on_prefix
        intro n hn
        apply iff_false_intro
        intro hBad
        exact hBad.2 (hC n hBad.1)
      _ = 0 := DaggerMazur.density_false _
  intro ε hε N₀
  refine ⟨N₀, le_refl _, ?_⟩
  have hBound := LAYER_MAX_LE_BAD N₀
  rw [hBadZero N₀] at hBound
  exact lt_of_le_of_lt hBound hε

/-- Conditional equivalence; it is not a proof of either side. -/
theorem ACTUAL_FRONTIER_IFF_COLLATZ
    (C₀ ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hFinite : ActualFiniteTail C₀ ρ B)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact ACTUAL_FINITE_TAIL_FRONTIER_PREDECESSOR_CLOSURE
      C₀ ρ B hρ0 hρ1 hFinite hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

end CollatzActualProfile
