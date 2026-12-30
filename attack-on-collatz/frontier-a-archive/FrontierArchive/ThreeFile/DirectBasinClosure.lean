import FrontierArchive.ThreeFile.ActualRestartProfile

set_option autoImplicit false

/-!
# Direct actual predecessor-basin pathway

The global terminal-tail assumption is bypassed, not asserted as proved.
For a fixed target c, every predecessor has orbit minimum at most c.
This supplies an elementary tail bound on that particular predecessor basin.
The final implication retains exactly ActualFrontier and
ActualPredecessorDensity. All original-source weights are preserved.

This new source has not been compiled in the preparation workspace.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace CollatzDirectBasin

open CollatzBrutalChain CollatzHypothesisDischarge CollatzActualProfile

/-! ## Finite harmonic facts: inclusive source cutoff N -/

theorem H_MONOTONE {X Y : ℕ} (hXY : X ≤ Y) :
    DaggerMazur.H X ≤ DaggerMazur.H Y := by
  unfold DaggerMazur.H
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hXY)
  intro n _hnY _hnX
  exact inv_nonneg.mpr (Nat.cast_nonneg n)

theorem H_UPPER_LOG (X : ℕ) :
    DaggerMazur.H X ≤ 1 + Real.log (X : ℝ) := by
  have h := harmonic_le_one_add_log X
  have hi : 0 ≤ (X : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg X)
  rw [DaggerMazur.H_eq_harmonic_sub_inv]
  linarith

/-- No counting estimate on a truncated orbit is substituted for support. -/
theorem MASS_LE_H_OF_SUPPORT (F : ℕ → Prop) (X L : ℕ)
    (hSupport : ∀ n, F n → n < L) :
    DaggerMazur.mass F X ≤ DaggerMazur.H L := by
  by_cases hXL : X ≤ L
  · exact (DaggerMazur.mass_le_H F X).trans (H_MONOTONE hXL)
  · have hLX : L ≤ X := by omega
    have heq : DaggerMazur.mass F L = DaggerMazur.mass F X := by
      apply DaggerMazur.mass_gap_eq hLX
      intro n hnL _hnX hnF
      have := hSupport n hnF
      omega
    rw [← heq]
    exact DaggerMazur.mass_le_H F L

private theorem nat_pow_mono_base {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    a ^ j ≤ b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

def basinMass (c N : ℕ) : ℝ :=
  DaggerMazur.density (Predecessor c) (N + 1)

def basinEarly (c N k : ℕ) : ℝ :=
  DaggerMazur.density (fun n => Predecessor c n ∧ absorbed k n) (N + 1)

def basinCoefficient (c : ℕ) : ℝ :=
  2 * Real.log (2 * (c : ℝ)) / Real.log 2

theorem BASIN_MASS_NONNEG (c N : ℕ) : 0 ≤ basinMass c N :=
  DaggerMazur.density_nonneg _ _

theorem BASIN_EARLY_NONNEG (c N k : ℕ) : 0 ≤ basinEarly c N k :=
  DaggerMazur.density_nonneg _ _

theorem BASIN_COEFFICIENT_NONNEG {c : ℕ} (hc : 0 < c) :
    0 ≤ basinCoefficient c := by
  have hcR : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hLog : 0 ≤ Real.log (2 * (c : ℝ)) := Real.log_nonneg (by linarith)
  have hTwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact div_nonneg (mul_nonneg (by norm_num) hLog) (le_of_lt hTwo)

/-! ## Actual arithmetic localization -/

theorem PREDECESSOR_MINIMUM_LE {c n : ℕ} (hn : Predecessor c n) :
    CollatzDagger.orbitMin n ≤ c := by
  rcases hn with ⟨_hnpos, t, ht⟩
  have h := ACTUAL_MINIMUM_LE_ITERATE n t
  rw [ht] at h
  exact h

theorem BASIN_EARLY_SIZE_BOUND {c k n : ℕ}
    (hn : Predecessor c n) (hEarly : absorbed k n) :
    n < (2 * c) ^ (2 ^ k) := by
  have hMin : 2 * CollatzDagger.orbitMin n ≤ 2 * c :=
    Nat.mul_le_mul_left 2 (PREDECESSOR_MINIMUM_LE hn)
  exact lt_of_lt_of_le (EARLY_FAILURE_MINIMUM_BOUND hEarly)
    (nat_pow_mono_base hMin (2 ^ k))

/-- A fixed predecessor target restricts terminal roots to a finite set.
It does not bound ordinary first-passage clocks. -/
theorem PREDECESSOR_FINITE_ROOT_LOCALIZATION {c n : ℕ}
    (hc : Bad c) (hn : Predecessor c n) :
    ∃ r : ℕ, CollatzDagger.isFailure r ∧ r < c ^ 2 ∧
      CollatzDagger.basin r n := by
  have hHit : ∃ t, JointCollatz.iter t n = c := by
    rcases hn.2 with ⟨t, ht⟩
    exact ⟨t, (ITER_EQ t n).trans ht⟩
  exact CollatzDagger.predecessor_localization
    ((BAD_IFF_DAGGER_BAD c).1 hc) hn.1 hHit

theorem BASIN_EARLY_PREFIX_BOUND (c N k : ℕ) :
    basinEarly c N k ≤
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) / DaggerMazur.H (N + 1) := by
  change DaggerMazur.mass (fun n => Predecessor c n ∧ absorbed k n) (N + 1) /
      DaggerMazur.H (N + 1) ≤
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) / DaggerMazur.H (N + 1)
  apply div_le_div_of_nonneg_right _ (DaggerMazur.H_nonneg (N + 1))
  apply MASS_LE_H_OF_SUPPORT
  intro n hn
  exact BASIN_EARLY_SIZE_BOUND hn.1 hn.2

theorem BASIN_EARLY_LOG_BOUND (c N k : ℕ) :
    basinEarly c N k ≤
      (1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ))) /
        DaggerMazur.H (N + 1) := by
  have hBase : ((2 * c : ℕ) : ℝ) = 2 * (c : ℝ) := by
    calc
      ((2 * c : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * (c : ℝ) := Nat.cast_mul 2 c
      _ = 2 * (c : ℝ) := by norm_num
  have hExponent : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    calc
      ((2 ^ k : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ k := Nat.cast_pow 2 k
      _ = (2 : ℝ) ^ k := by norm_num
  have hLog : Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) =
      (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
    calc
      Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) =
          Real.log (((2 * c : ℕ) : ℝ) ^ (2 ^ k)) :=
        congrArg Real.log (Nat.cast_pow (2 * c) (2 ^ k))
      _ = ((2 ^ k : ℕ) : ℝ) * Real.log ((2 * c : ℕ) : ℝ) :=
        Real.log_pow ((2 * c : ℕ) : ℝ) (2 ^ k)
      _ = (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
        rw [hBase, hExponent]
  have hu : DaggerMazur.H ((2 * c) ^ (2 ^ k)) ≤
      1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) := by
    calc
      DaggerMazur.H ((2 * c) ^ (2 ^ k)) ≤
          1 + Real.log (((2 * c) ^ (2 ^ k) : ℕ) : ℝ) :=
        H_UPPER_LOG ((2 * c) ^ (2 ^ k))
      _ = 1 + (2 : ℝ) ^ k * Real.log (2 * (c : ℝ)) :=
        congrArg (fun x : ℝ => 1 + x) hLog
  exact (BASIN_EARLY_PREFIX_BOUND c N k).trans
    (div_le_div_of_nonneg_right hu (DaggerMazur.H_nonneg (N + 1)))

private theorem absorbed_mono {i j n : ℕ} (hij : i ≤ j)
    (hi : absorbed i n) : absorbed j n := by
  rcases hi with ⟨k, hk, hLayer⟩
  exact ⟨k, lt_of_lt_of_le hk hij, hLayer⟩

/-- Intersect only the early part with the fixed basin. This avoids replacing
its tail by the larger global early-failure mass. -/
theorem BASIN_COVER_MASS {c : ℕ} (hc : Bad c) (N k M : ℕ)
    (hCover : K N ≤ k + M) :
    basinMass c N + absorbedMass N k ≤
      basinEarly c N k + absorbedMass N (k + M) := by
  classical
  have hm : DaggerMazur.mass (Predecessor c) (N + 1) +
      DaggerMazur.mass (absorbed k) (N + 1) ≤
      DaggerMazur.mass (fun n => Predecessor c n ∧ absorbed k n) (N + 1) +
      DaggerMazur.mass (absorbed (k + M)) (N + 1) := by
    unfold DaggerMazur.mass
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n hn
    have hnN : n ≤ N := by have := Finset.mem_range.mp hn; omega
    by_cases hp : Predecessor c n
    · have hEnd : absorbed (k + M) n :=
        (BAD_IFF_ABSORBED_CUTOFF hCover hnN).1
          (PREDECESSORS_OF_BAD_ARE_BAD hc hp)
      by_cases he : absorbed k n
      · simp [hp, he, hEnd]
      · simp [hp, he, hEnd]
    · by_cases he : absorbed k n
      · have hEnd : absorbed (k + M) n := absorbed_mono (by omega) he
        simp [hp, he, hEnd]
      · simp only [hp, he, false_and, if_false, zero_add]
        by_cases hEnd : absorbed (k + M) n
        · simpa only [if_pos hEnd] using
            (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
        · simpa only [if_neg hEnd] using (le_refl (0 : ℝ))
  have hd := div_le_div_of_nonneg_right hm (DaggerMazur.H_nonneg (N + 1))
  simpa only [basinMass, basinEarly, absorbedMass, DaggerMazur.density, add_div]
    using hd

theorem BASIN_WINDOW_SPLIT {c : ℕ} (hc : Bad c) (N M : ℕ) :
    basinMass c N ≤ (M : ℝ) * layerMax N + basinEarly c N (K N - M) := by
  have hCover : K N ≤ (K N - M) + M := by omega
  have hb := BASIN_COVER_MASS hc N (K N - M) M hCover
  have ha := ABSORBED_ADD_BOUND N (K N - M) M
  linarith

/-! ## Depth cutoff versus harmonic normalization -/

theorem K_POS {N : ℕ} (hN : 2 ≤ N) : 0 < K N := by
  by_contra hk
  have hz : K N = 0 := by omega
  have hs := K_SPEC N
  rw [hz] at hs
  norm_num [tower] at hs
  omega

/-- The factor 2 is from minimality of K, not an asymptotic approximation. -/
theorem K_POWER_HARMONIC_BOUND {N : ℕ} (hK : 0 < K N) :
    (2 : ℝ) ^ K N * Real.log 2 ≤ 2 * DaggerMazur.H (N + 1) := by
  have hBand : tower (K N - 1) ≤ N := K_MINIMAL (by omega)
  have hPos : 0 < ((tower (K N - 1) : ℕ) : ℝ) := by
    unfold tower
    positivity
  have hCast : ((tower (K N - 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show tower (K N - 1) ≤ N + 1 by omega)
  have hLog := Real.log_le_log hPos hCast
  have hBase : (2 : ℝ) ^ (K N - 1) * Real.log 2 ≤ DaggerMazur.H (N + 1) := by
    have hh := hLog.trans (DaggerMazur.log_le_H (N + 1))
    simpa only [tower, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hh
  have hPow : (2 : ℝ) ^ K N = 2 * (2 : ℝ) ^ (K N - 1) := by
    calc
      (2 : ℝ) ^ K N = 2 ^ ((K N - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (K N - 1) := by rw [pow_succ]; ring
  rw [hPow]
  nlinarith

theorem K_WINDOW_POWER_RATIO {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hMK : M ≤ K N) :
    (2 : ℝ) ^ (K N - M) / DaggerMazur.H (N + 1) ≤
      (2 * (1 / 2 : ℝ) ^ M) / Real.log 2 := by
  have hH : 0 < DaggerMazur.H (N + 1) := DaggerMazur.H_pos (by omega)
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K N := by omega
  have hBase := K_POWER_HARMONIC_BOUND hK
  have hInv : (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  have hSplit : (2 : ℝ) ^ K N = 2 ^ (K N - M) * 2 ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hCancel : (2 : ℝ) ^ K N * (1 / 2 : ℝ) ^ M = 2 ^ (K N - M) := by
    rw [hSplit, mul_assoc, hInv, mul_one]
  have hScaled : (2 : ℝ) ^ (K N - M) * Real.log 2 ≤
      (2 * DaggerMazur.H (N + 1)) * (1 / 2 : ℝ) ^ M := by
    calc
      (2 : ℝ) ^ (K N - M) * Real.log 2 =
          ((2 : ℝ) ^ K N * Real.log 2) * (1 / 2 : ℝ) ^ M := by
            rw [mul_right_comm, hCancel]
      _ ≤ (2 * DaggerMazur.H (N + 1)) * (1 / 2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right hBase (pow_nonneg (by norm_num) _)
  apply (div_le_div_iff₀ hH hLog).2
  nlinarith

/-- Exact finite basin estimate; no global Tao tail enters. -/
theorem BASIN_EARLY_WINDOW_BOUND {c : ℕ} (hc : 0 < c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinEarly c N (K N - M) ≤
      basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
  by_cases hMK : M ≤ K N
  · have hRatio := K_WINDOW_POWER_RATIO hN hM hMK
    have hcR : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
    have hLog : 0 ≤ Real.log (2 * (c : ℝ)) := Real.log_nonneg (by linarith)
    have hMul := mul_le_mul_of_nonneg_right hRatio hLog
    calc
      basinEarly c N (K N - M) ≤
          (1 + (2 : ℝ) ^ (K N - M) * Real.log (2 * (c : ℝ))) /
            DaggerMazur.H (N + 1) := BASIN_EARLY_LOG_BOUND c N (K N - M)
      _ = ((2 : ℝ) ^ (K N - M) / DaggerMazur.H (N + 1)) *
            Real.log (2 * (c : ℝ)) + 1 / DaggerMazur.H (N + 1) := by ring
      _ ≤ ((2 * (1 / 2 : ℝ) ^ M) / Real.log 2) *
            Real.log (2 * (c : ℝ)) + 1 / DaggerMazur.H (N + 1) :=
        _root_.add_le_add hMul (le_refl (1 / DaggerMazur.H (N + 1)))
      _ = basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
        unfold basinCoefficient
        ring
  · have hZero : K N - M = 0 := by omega
    have hEarly : basinEarly c N (K N - M) = 0 := by
      classical
      simp [hZero, basinEarly, absorbed, DaggerMazur.density, DaggerMazur.mass]
    rw [hEarly]
    exact add_nonneg
      (mul_nonneg (BASIN_COEFFICIENT_NONNEG hc) (pow_nonneg (by norm_num) _))
      (div_nonneg (by norm_num) (DaggerMazur.H_nonneg _))

theorem DIRECT_BASIN_TERMINAL_BOUND {c : ℕ} (hc : Bad c)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    basinMass c N ≤ (M : ℝ) * layerMax N +
      basinCoefficient c * (1 / 2 : ℝ) ^ M + 1 / DaggerMazur.H (N + 1) := by
  have hs := BASIN_WINDOW_SPLIT hc N M
  have he := BASIN_EARLY_WINDOW_BOUND hc.1 N M hN hM
  linarith

/-! ## Preserve the fixed-target density rather than only total bad mass -/

theorem BASIN_POSITIVE_HARMONIC_GAP {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ,
      N₀ ≤ N → η ≤ basinMass c N := by
  rcases DaggerMazur.positive_harmonic_lower hDensity with ⟨η, hη, hEvent⟩
  rcases eventually_atTop.1 hEvent with ⟨N₀, hN₀⟩
  refine ⟨η, hη, N₀, ?_⟩
  intro N hN
  exact hN₀ (N + 1) (by omega)

/-- The fixed basin forces a positive maximal-layer floor without a Tao input. -/
theorem BAD_BASIN_FORCES_HEAVY_WINDOW {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ,
      1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → η / 2 < (M : ℝ) * layerMax N := by
  rcases BASIN_POSITIVE_HARMONIC_GAP hDensity with ⟨η, hη, NGap, hGap⟩
  have hQuarter : 0 < η / 4 := by linarith
  rcases GEOMETRIC_SELECTOR_AFTER (basinCoefficient c) (1 / 2)
      (by norm_num) (by norm_num) (η / 4) hQuarter 1 with ⟨M, hM, hGeo⟩
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL 1 (η / 4) hQuarter with ⟨NErr, hErr⟩
  refine ⟨η, hη, M, by omega, max 1 (max NGap NErr), le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hNGap : NGap ≤ N := by omega
  have hNErr : NErr ≤ N := by omega
  have hg := hGap N hNGap
  have he := hErr N hNErr
  have hs := DIRECT_BASIN_TERMINAL_BOUND hc N M hN1 (by omega)
  linarith

theorem BAD_BASIN_FORCES_LAYER_FLOOR {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  rcases BAD_BASIN_FORCES_HEAVY_WINDOW hc hDensity with
    ⟨η, hη, M, hM, N₀, _hN₀, hHeavy⟩
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨η / (2 * (M : ℝ)), by positivity, N₀, ?_⟩
  intro N hN
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (M : ℝ))).2
  have hh := hHeavy N hN
  nlinarith

theorem BAD_BASIN_CONTRADICTS_FRONTIER {c : ℕ} (hc : Bad c)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c))
    (hFrontier : ActualFrontier) : False := by
  rcases BAD_BASIN_FORCES_LAYER_FLOOR hc hDensity with ⟨δ, hδ, N₀, hFloor⟩
  rcases hFrontier δ hδ N₀ with ⟨N, hN, hSmall⟩
  exact (not_lt_of_ge (le_of_lt (hFloor N hN))) hSmall

/-- Main reorganized closure: no tail, no profile, and no numerical parameter. -/
theorem ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    (hFrontier : ActualFrontier) (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_CONTRADICTS_FRONTIER hc (hPred c hc.1 hc3) hFrontier

theorem ACTUAL_FRONTIER_IFF_COLLATZ_NO_TAO
    (hPred : ActualPredecessorDensity) : ActualFrontier ↔ Collatz := by
  constructor
  · intro hFrontier
    exact ACTUAL_FRONTIER_PREDECESSOR_CLOSURE hFrontier hPred
  · exact ACTUAL_FRONTIER_OF_COLLATZ

/-- Failure with predecessor density gives a uniform-in-N positive layer floor. -/
theorem COUNTEREXAMPLE_FORCES_EVENTUAL_LAYER_FLOOR
    (hPred : ActualPredecessorDensity) (hNot : ¬ Collatz) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → δ < layerMax N := by
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_FORCES_LAYER_FLOOR hc (hPred c hc.1 hc3)

end CollatzDirectBasin
