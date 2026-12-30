import FrontierArchive.Imports

/-!
Finite dyadic root counting and its half-harmonic consequence.
The root-count estimate is an explicit hypothesis. The weighted estimate is
derived here by partitioning into actual dyadic shells.
-/

noncomputable section

open scoped BigOperators

namespace CollatzHalfHeight

def rootPrefix (A : Finset Nat) (K : Nat) : Finset Nat :=
  A.filter (fun e => e < 2 ^ K)

def rootShell (A : Finset Nat) (k : Nat) : Finset Nat :=
  A.filter (fun e => 2 ^ k ≤ e ∧ e < 2 ^ (k + 1))

def rootHalfMass (A : Finset Nat) (K : Nat) : ℝ :=
  ∑ e ∈ rootPrefix A K, 1 / Real.sqrt (e : ℝ)

def rootShellHalfMass (A : Finset Nat) (k : Nat) : ℝ :=
  ∑ e ∈ rootShell A k, 1 / Real.sqrt (e : ℝ)

theorem rootHalfMass_zero (A : Finset Nat)
    (hPositive : ∀ e ∈ A, 0 < e) : rootHalfMass A 0 = 0 := by
  unfold rootHalfMass rootPrefix
  rw [Finset.sum_filter]
  apply Finset.sum_eq_zero
  intro e he
  have hp := hPositive e he
  simp only [pow_zero]
  have hh : ¬e < 1 := by omega
  simp [hh]

theorem ROOT_DYADIC_PARTITION (A : Finset Nat) (K : Nat) :
    rootHalfMass A (K + 1) =
      rootHalfMass A K + rootShellHalfMass A K := by
  have hpow : (2 : Nat) ^ K ≤ 2 ^ (K + 1) := by
    rw [pow_succ]
    omega
  unfold rootHalfMass rootShellHalfMass rootPrefix rootShell
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hlo : e < 2 ^ K
  · have hhi : e < 2 ^ (K + 1) := lt_of_lt_of_le hlo hpow
    have hnlo : ¬2 ^ K ≤ e := by omega
    simp [hlo, hhi, hnlo]
  · have hge : 2 ^ K ≤ e := by omega
    by_cases hhi : e < 2 ^ (K + 1)
    · simp [hlo, hhi, hge]
    · simp [hlo, hhi]

theorem root_sqrt_dyadic_lower (k e : Nat) (he : 2 ^ k ≤ e) :
    Real.sqrt 2 ^ k ≤ Real.sqrt (e : ℝ) := by
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt (2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k := by
    calc
      (Real.sqrt (2 : ℝ) ^ k) ^ 2 =
          (Real.sqrt (2 : ℝ) ^ 2) ^ k := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
      _ = (2 : ℝ) ^ k := by rw [hs]
  have hcast : (2 : ℝ) ^ k ≤ (e : ℝ) := by exact_mod_cast he
  calc
    Real.sqrt 2 ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
      rw [← hsq, Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 : ℝ) ^ k)]
    _ ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt hcast

theorem ROOT_HALF_HARMONIC_SHELL_BOUND
    (A : Finset Nat) (k : Nat) (C q : ℝ)
    (hCount : (rootShell A k).card ≤ C * (Real.sqrt 2 * q) ^ k) :
    rootShellHalfMass A k ≤ C * q ^ k := by
  have hp : 0 < Real.sqrt (2 : ℝ) ^ k := by positivity
  have hterm : ∀ e ∈ rootShell A k,
      1 / Real.sqrt (e : ℝ) ≤ 1 / (Real.sqrt 2 ^ k) := by
    intro e he
    have hlo : 2 ^ k ≤ e := (Finset.mem_filter.mp he).2.1
    exact one_div_le_one_div_of_le hp (root_sqrt_dyadic_lower k e hlo)
  unfold rootShellHalfMass
  calc
    ∑ e ∈ rootShell A k, 1 / Real.sqrt (e : ℝ) ≤
        ∑ _e ∈ rootShell A k, 1 / (Real.sqrt 2 ^ k) :=
      Finset.sum_le_sum hterm
    _ = (rootShell A k).card / (Real.sqrt 2 ^ k) := by
      simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ (C * (Real.sqrt 2 * q) ^ k) / (Real.sqrt 2 ^ k) :=
      div_le_div_of_nonneg_right hCount (le_of_lt hp)
    _ = C * q ^ k := by
      rw [mul_pow]
      field_simp [ne_of_gt hp] <;> ring

theorem root_geom_sum_mul (q : ℝ) (K : Nat) :
    (q - 1) * (∑ k ∈ Finset.range K, q ^ k) = q ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem root_geom_sum_le (q : ℝ) (hq : 1 < q) (K : Nat) :
    (∑ k ∈ Finset.range K, q ^ k) ≤ q ^ K / (q - 1) := by
  have hp : 0 < q - 1 := by linarith
  apply (le_div_iff₀ hp).2
  have h := root_geom_sum_mul q K
  nlinarith

theorem ROOT_HALF_HARMONIC_FROM_SHELL_COUNTS
    (A : Finset Nat) (C q : ℝ)
    (hPositive : ∀ e ∈ A, 0 < e)
    (hC : 0 ≤ C) (hq : 1 < q)
    (K : Nat)
    (hCount : ∀ k < K, (rootShell A k).card ≤
      C * (Real.sqrt 2 * q) ^ k) :
    rootHalfMass A K ≤ C / (q - 1) * q ^ K := by
  have hprefix : ∀ K, (∀ k < K, (rootShell A k).card ≤
      C * (Real.sqrt 2 * q) ^ k) → rootHalfMass A K ≤
      C * (∑ k ∈ Finset.range K, q ^ k) := by
    intro K
    induction K with
    | zero =>
      intro hCounts
      simp [rootHalfMass_zero A hPositive]
    | succ K ih =>
      intro hCounts
      rw [ROOT_DYADIC_PARTITION, Finset.sum_range_succ, mul_add]
      have hPrevious : ∀ k < K, (rootShell A k).card ≤
          C * (Real.sqrt 2 * q) ^ k := by
        intro k hk
        exact hCounts k (by omega)
      exact add_le_add (ih hPrevious)
        (ROOT_HALF_HARMONIC_SHELL_BOUND A K C q (hCounts K (by omega)))
  calc
    rootHalfMass A K ≤ C * (∑ k ∈ Finset.range K, q ^ k) := hprefix K hCount
    _ ≤ C * (q ^ K / (q - 1)) :=
      mul_le_mul_of_nonneg_left (root_geom_sum_le q hq K) hC
    _ = C / (q - 1) * q ^ K := by ring

/-- A prefix count at the next dyadic endpoint bounds the current shell.
Writing s = sqrt(2)*q, this changes only the constant from C to C*s. -/
theorem ROOT_HALF_HARMONIC_FROM_PREFIX_COUNTS
    (A : Finset Nat) (C q : ℝ)
    (hPositive : ∀ e ∈ A, 0 < e)
    (hC : 0 ≤ C) (hq : 1 < q)
    (K : Nat)
    (hCount : ∀ k ≤ K, (rootPrefix A k).card ≤
      C * (Real.sqrt 2 * q) ^ k) :
    rootHalfMass A K ≤
      (C * (Real.sqrt 2 * q)) / (q - 1) * q ^ K := by
  have hq0 : 0 ≤ q := by linarith
  have hC' : 0 ≤ C * (Real.sqrt 2 * q) := by positivity
  apply ROOT_HALF_HARMONIC_FROM_SHELL_COUNTS A
    (C * (Real.sqrt 2 * q)) q hPositive hC' hq K
  intro k hk
  have hsub : rootShell A k ⊆ rootPrefix A (k + 1) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heA, heLo, heHi⟩
    exact Finset.mem_filter.mpr ⟨heA, heHi⟩
  have hcard : ((rootShell A k).card : ℝ) ≤
      ((rootPrefix A (k + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    ((rootShell A k).card : ℝ) ≤ ((rootPrefix A (k + 1)).card : ℝ) := hcard
    _ ≤ C * (Real.sqrt 2 * q) ^ (k + 1) := hCount (k + 1) (by omega)
    _ = (C * (Real.sqrt 2 * q)) * (Real.sqrt 2 * q) ^ k := by
      rw [pow_succ]
      ring

end CollatzHalfHeight
