import FrontierArchive.Crown.WeightedCounting
import FrontierArchive.Crown.RootBudget
import FrontierArchive.Crown.GeometricBudget

open scoped BigOperators

namespace CollatzHalfHeight

theorem block_two_mul_le_two_pow (L : ℕ) (hL : 2 ≤ L) :
    2 * L ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ]
      omega

theorem block_denominator_lower (L : ℕ) (hL : 2 ≤ L) :
    (2 : ℝ) ^ L / 2 ≤ (2 : ℝ) ^ L - (L : ℝ) := by
  have h : (2 : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast block_two_mul_le_two_pow L hL
  linarith

theorem block_denominator_positive (L : ℕ) (hL : 2 ≤ L) :
    0 < (2 : ℝ) ^ L - (L : ℝ) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ L / 2 := by positivity
  exact hp.trans_le (block_denominator_lower L hL)

theorem block_sqrt_power_square (L : ℕ) :
    (Real.sqrt (2 : ℝ) ^ L) ^ 2 = (2 : ℝ) ^ L := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (Real.sqrt (2 : ℝ) ^ L) ^ 2 =
        (Real.sqrt (2 : ℝ) ^ 2) ^ L := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm L 2]
    _ = (2 : ℝ) ^ L := by rw [hs]

theorem block_sqrt_two_power (L : ℕ) :
    Real.sqrt (((2 : ℕ) ^ L : ℕ) : ℝ) = Real.sqrt (2 : ℝ) ^ L := by
  have hcast : (((2 : ℕ) ^ L : ℕ) : ℝ) = (2 : ℝ) ^ L := by norm_cast
  rw [hcast, ← block_sqrt_power_square L,
    Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 : ℝ) ^ L)]

/-- Normalize the half-height/root-mass bound on an actual superdyadic block. -/
theorem NORMALIZED_ROOT_BOUND
    (N H C q : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hq : 1 < q)
    (hCount : N ≤ 84 * H * Real.sqrt (2 : ℝ) ^ L *
      (C / (q - 1) * q ^ L)) :
    N / ((2 : ℝ) ^ L - (L : ℝ)) ≤
      (168 * C / (q - 1)) * (H * (q / Real.sqrt 2) ^ L) := by
  have hD : 0 < (2 : ℝ) ^ L - (L : ℝ) := block_denominator_positive L hL
  have hQ : 0 < q - 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hs : 0 < Real.sqrt (2 : ℝ) ^ L := by positivity
  have hNumerator : 0 ≤ 84 * H * Real.sqrt (2 : ℝ) ^ L *
      (C / (q - 1) * q ^ L) := by positivity
  calc
    N / ((2 : ℝ) ^ L - (L : ℝ)) ≤
        (84 * H * Real.sqrt (2 : ℝ) ^ L * (C / (q - 1) * q ^ L)) /
          ((2 : ℝ) ^ L - (L : ℝ)) :=
      div_le_div_of_nonneg_right hCount hD.le
    _ ≤ (84 * H * Real.sqrt (2 : ℝ) ^ L * (C / (q - 1) * q ^ L)) /
          ((2 : ℝ) ^ L / 2) :=
      div_le_div_of_nonneg_left hNumerator (by positivity)
        (block_denominator_lower L hL)
    _ = (168 * C / (q - 1)) * (H * (q / Real.sqrt 2) ^ L) := by
      rw [div_pow, ← block_sqrt_power_square L]
      field_simp [ne_of_gt hs, ne_of_gt hQ]
      <;> ring

/-- The finite superdyadic estimate uses actual first arrivals and an explicit
root-shell count. The contraction condition is needed only for its limit. -/
theorem SHORT_BLOCK_GEOMETRIC_BOUND
    (s A : Finset ℕ) (d e : ℕ → ℕ) (L p : ℕ) (C q : ℝ)
    (hL : 4 ≤ L) (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hTargetRange : ∀ m ∈ A, m < 2 ^ L)
    (hLanding : ∀ n ∈ s, e n ∈ A)
    (hFirst : ∀ n ∈ s, FirstHit n (e n) (d n))
    (hRange : ∀ n ∈ s, n ≤ 2 ^ L)
    (hOdd : ∀ n ∈ s, oddCount n (d n) ≤ L / p)
    (hShell : ∀ k < L, (rootShell A k).card ≤
      C * (Real.sqrt 2 * q) ^ k) :
    (s.card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) ≤
      (168 * C / (q - 1)) *
        (6 * (q / Real.sqrt 2) ^ p) ^ (L / p) := by
  have hPrefix : rootPrefix A L = A := by
    unfold rootPrefix
    exact Finset.filter_eq_self.mpr hTargetRange
  have hMass : (∑ m ∈ A, (Real.sqrt (m : ℝ))⁻¹) ≤
      C / (q - 1) * q ^ L := by
    have h := ROOT_HALF_HARMONIC_FROM_SHELL_COUNTS A C q
      hTargets hC hq L hShell
    simpa only [rootHalfMass, hPrefix, one_div] using h
  have hCount := FIRST_HIT_WEIGHTED_ROOT_COUNT s A d e (2 ^ L) (L / p)
    hPositive hTargets hLanding hFirst hRange hOdd
  rw [block_sqrt_two_power L] at hCount
  let H : ℝ := (3 : ℝ) ^ (L / p) * Real.sqrt ((L / p : ℕ) + 1 : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hCount' : (s.card : ℝ) ≤
      84 * H * Real.sqrt (2 : ℝ) ^ L * (C / (q - 1) * q ^ L) := by
    have h := hCount.trans
      (mul_le_mul_of_nonneg_left hMass (by positivity))
    simpa only [H, Nat.cast_add, Nat.cast_one, mul_assoc] using h
  have hNormalized := NORMALIZED_ROOT_BOUND (s.card : ℝ) H C q L
    (by omega) hH hC hq hCount'
  have hBudget : H * (q / Real.sqrt 2) ^ L ≤
      (6 * (q / Real.sqrt 2) ^ p) ^ (L / p) := by
    simpa only [H] using budget_domination q L p (by linarith) hqUpper
  have hConstant : 0 ≤ 168 * C / (q - 1) := by positivity
  exact hNormalized.trans (mul_le_mul_of_nonneg_left hBudget hConstant)

/-- Exact finite odd-step splitting with the derived superdyadic envelope. -/
theorem BLOCK_ODD_TAIL_GEOMETRIC_GAP
    (s A : Finset ℕ) (d e : ℕ → ℕ) (L p : ℕ) (C q : ℝ)
    (hL : 4 ≤ L) (hC : 0 ≤ C) (hq : 1 < q) (hqUpper : q ≤ Real.sqrt 2)
    (hPositive : ∀ n ∈ s, 0 < n)
    (hTargets : ∀ m ∈ A, 0 < m)
    (hTargetRange : ∀ m ∈ A, m < 2 ^ L)
    (hLanding : ∀ n ∈ s, e n ∈ A)
    (hFirst : ∀ n ∈ s, FirstHit n (e n) (d n))
    (hRange : ∀ n ∈ s, n ≤ 2 ^ L)
    (hShell : ∀ k < L, (rootShell A k).card ≤
      C * (Real.sqrt 2 * q) ^ k) :
    0 ≤ (s.card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) -
      ((oddLong s d (L / p)).card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) ∧
    (s.card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) -
      ((oddLong s d (L / p)).card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) ≤
      (168 * C / (q - 1)) *
        (6 * (q / Real.sqrt 2) ^ p) ^ (L / p) := by
  have hShort := SHORT_BLOCK_GEOMETRIC_BOUND
    (oddShort s d (L / p)) A d e L p C q hL hC hq hqUpper
    (fun n hn => hPositive n (Finset.mem_filter.mp hn).1)
    hTargets hTargetRange
    (fun n hn => hLanding n (Finset.mem_filter.mp hn).1)
    (fun n hn => hFirst n (Finset.mem_filter.mp hn).1)
    (fun n hn => hRange n (Finset.mem_filter.mp hn).1)
    (fun _n hn => (Finset.mem_filter.mp hn).2) hShell
  have hPartition : (s.card : ℝ) =
      ((oddShort s d (L / p)).card : ℝ) +
        ((oddLong s d (L / p)).card : ℝ) := by
    exact_mod_cast ODD_STEP_PARTITION s d (L / p)
  have hGap :
      (s.card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) -
        ((oddLong s d (L / p)).card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) =
      ((oddShort s d (L / p)).card : ℝ) / ((2 : ℝ) ^ L - (L : ℝ)) := by
    rw [hPartition]
    ring
  rw [hGap]
  exact ⟨div_nonneg (Nat.cast_nonneg _)
    (block_denominator_positive L (by omega)).le, hShort⟩

end CollatzHalfHeight
