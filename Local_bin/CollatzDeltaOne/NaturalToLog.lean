import LogMass

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

namespace ConditionalClosure

open scoped BigOperators

namespace NaturalLogBridge

def indicator (p : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if p n then 1 else 0

theorem indicator_le_one (p : ℕ → Prop) (n : ℕ) : indicator p n ≤ 1 := by
  classical
  by_cases hp : p n <;> simp [indicator, hp]

/-- Convert the inherited list count without changing its exclusive cutoff. -/
theorem count_eq_sum_indicator (p : ℕ → Prop) (X : ℕ) :
    (DensityCounts.count p X : ℝ) = ∑ n ∈ Finset.range X, indicator p n := by
  classical
  induction X with
  | zero => simp [DensityCounts.count, DensityCounts.members]
  | succ X ih =>
    have hcount : DensityCounts.count p (X + 1) =
        DensityCounts.count p X + (if p X then 1 else 0) := by
      by_cases hp : p X <;>
        simp [DensityCounts.count, DensityCounts.members, List.range_succ,
          List.filter_append, hp]
    rw [hcount, Nat.cast_add, Finset.sum_range_succ, ih]
    by_cases hp : p X <;> simp [indicator, hp]

theorem sum_positive_eq_sum_range (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, f n) = ∑ n ∈ Finset.range X, f (n + 1) := by
  symm
  refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    have hnX := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n _ m _ hnm
    omega
  · intro m hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
    refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro n _
    rfl

theorem harmonic_eq_sum_range (X : ℕ) :
    harmonic X = ∑ n ∈ Finset.range X, ((n : ℝ) + 1)⁻¹ := by
  unfold harmonic
  rw [sum_positive_eq_sum_range]
  simp only [Nat.cast_add, Nat.cast_one]

theorem harmonic_le_succ (X : ℕ) : harmonic X ≤ harmonic (X + 1) := by
  rw [harmonic_eq_sum_range X, harmonic_eq_sum_range (X + 1),
    Finset.sum_range_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))

theorem harmonic_pos {X : ℕ} (hX : 1 ≤ X) : 0 < harmonic X := by
  have h := Finset.single_le_sum
    (s := Finset.Icc 1 X) (f := fun n : ℕ => (n : ℝ)⁻¹)
    (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    (show 1 ∈ Finset.Icc 1 X from Finset.mem_Icc.mpr ⟨le_rfl, hX⟩)
  have h1 : (1 : ℝ) ≤ harmonic X := by
    simpa only [Nat.cast_one, inv_one, harmonic] using h
  exact lt_of_lt_of_le zero_lt_one h1

/-- Finite summation by parts, proved by an induction with a remainder term. -/
theorem weighted_prefix_le (f g : ℕ → ℝ) (M : ℝ)
    (hprefix : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ M)
    (hg0 : ∀ n : ℕ, 0 ≤ g n)
    (hg : ∀ n : ℕ, g (n + 1) ≤ g n) (X : ℕ) :
    (∑ n ∈ Finset.range X, f n * g n) ≤ M * g 0 := by
  have hstrong : ∀ N : ℕ, (∑ n ∈ Finset.range N, f n * g n) ≤
      M * g 0 + ((∑ n ∈ Finset.range N, f n) - M) * g N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hprefix (N + 1)))
        (sub_nonneg.mpr (hg N))
      rw [Finset.sum_range_succ] at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith
  have hend := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hprefix X)) (hg0 X)
  have hs := hstrong X
  linarith

/-- Moving the denominator from n to n+1 costs at most the contribution at 0. -/
theorem shifted_weight_le (p : ℕ → Prop) (X : ℕ) :
    (∑ n ∈ Finset.range (X + 1), indicator p n * ((n : ℝ) + 1)⁻¹) ≤
      logWeight p X + 1 := by
  classical
  rw [Finset.sum_range_succ']
  have hs : (∑ n ∈ Finset.range X,
      indicator p (n + 1) * (((n + 1 : ℕ) : ℝ) + 1)⁻¹) ≤ logWeight p X := by
    rw [logWeight, sum_positive_eq_sum_range]
    apply Finset.sum_le_sum
    intro n _
    by_cases hp : p (n + 1)
    · simp only [indicator, hp, ite_true, one_mul]
      exact inv_anti₀ (by positivity) (by linarith)
    · simp [indicator, hp]
  have hz : indicator p 0 * ((0 : ℝ) + 1)⁻¹ ≤ 1 := by
    simpa using indicator_le_one p 0
  simpa only [Nat.cast_zero] using add_le_add hs hz

/-- An endpoint count bound for the original positive-start harmonic weight. -/
theorem count_le_cutoff_mul_logWeight (p : ℕ → Prop) (X : ℕ) :
    (DensityCounts.count p (X + 1) : ℝ) ≤ (X : ℝ) * logWeight p X + 1 := by
  classical
  rw [count_eq_sum_indicator, Finset.sum_range_succ']
  have hs : (∑ n ∈ Finset.range X, indicator p (n + 1)) ≤
      (X : ℝ) * logWeight p X := by
    rw [logWeight, sum_positive_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hnX : n + 1 ≤ X := by
      have := Finset.mem_range.mp hn
      omega
    by_cases hp : p (n + 1)
    · simp only [indicator, hp, ite_true]
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show (0 : ℝ) < (n + 1 : ℕ) by positivity)).mpr
      simpa only [one_mul] using (Nat.cast_le.mpr hnX : ((n + 1 : ℕ) : ℝ) ≤ X)
    · simp [indicator, hp]
  exact add_le_add hs (indicator_le_one p 0)

/-- The finite weighted bound includes both the initial cutoff and the point 0. -/
theorem harmonic_le_logWeight (p : ℕ → Prop) (c X₀ : ℕ)
    (hcount : ∀ X : ℕ, X₀ ≤ X → X ≤ c * DensityCounts.count p X) (X : ℕ) :
    harmonic X ≤ (c : ℝ) * logWeight p X + ((X₀ : ℝ) + c) := by
  have hall : ∀ N : ℕ, N ≤ c * DensityCounts.count p N + X₀ := by
    intro N
    by_cases hN : X₀ ≤ N
    · have := hcount N hN
      omega
    · omega
  have hprefix : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ((1 : ℝ) - (c : ℝ) * indicator p n)) ≤ X₀ := by
    intro N
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← count_eq_sum_indicator]
    have hreal : (N : ℝ) ≤ (c : ℝ) * (DensityCounts.count p N : ℝ) + X₀ := by
      exact_mod_cast hall N
    have hsub : (N : ℝ) - (c : ℝ) * (DensityCounts.count p N : ℝ) ≤ X₀ := by
      linarith
    simpa using hsub
  have hw := weighted_prefix_le
    (fun n => (1 : ℝ) - (c : ℝ) * indicator p n)
    (fun n => ((n : ℝ) + 1)⁻¹) (X₀ : ℝ) hprefix
    (fun n => inv_nonneg.mpr (by positivity))
    (fun n => by
      apply inv_anti₀ (by positivity)
      simp only [Nat.cast_add, Nat.cast_one]
      linarith) (X + 1)
  have hid : (∑ n ∈ Finset.range (X + 1),
      ((1 : ℝ) - (c : ℝ) * indicator p n) * ((n : ℝ) + 1)⁻¹) =
      harmonic (X + 1) - (c : ℝ) *
        (∑ n ∈ Finset.range (X + 1), indicator p n * ((n : ℝ) + 1)⁻¹) := by
    rw [harmonic_eq_sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hid] at hw
  norm_num only [Nat.cast_zero, zero_add, inv_one, mul_one] at hw
  have hm := mul_le_mul_of_nonneg_left (shifted_weight_le p X) (Nat.cast_nonneg c)
  have hh := harmonic_le_succ X
  linarith

/-- Explicit, non-sharp lower bound; no infinite-series limit is needed. -/
theorem quantitative_transfer (p : ℕ → Prop) (c X₀ : ℕ) (hc : 0 < c)
    (hcount : ∀ X : ℕ, X₀ ≤ X → X ≤ c * DensityCounts.count p X)
    (X : ℕ) (hX : max X₀ (2 * c) ≤ X) :
    (((2 : ℝ) * ((X₀ : ℝ) + c) + 1) * c)⁻¹ ≤ logMass p X := by
  let K : ℝ := (X₀ : ℝ) + c
  let B : ℝ := (2 * K + 1) * c
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hK : 0 ≤ K := add_nonneg (Nat.cast_nonneg X₀) (Nat.cast_nonneg c)
  have hB : 0 < B := mul_pos (by linarith) hcR
  have hXc : 2 * c ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hXcR : (2 : ℝ) * c ≤ X := by exact_mod_cast hXc
  have hd : (X : ℝ) + 1 ≤ (c : ℝ) * (DensityCounts.count p (X + 1) : ℝ) := by
    exact_mod_cast hcount (X + 1) (by omega)
  have he := mul_le_mul_of_nonneg_left
    (count_le_cutoff_mul_logWeight p X) (Nat.cast_nonneg c)
  have hprod : (X : ℝ) * 1 ≤ (X : ℝ) * (2 * (c : ℝ) * logWeight p X) := by
    nlinarith
  have hone : (1 : ℝ) ≤ 2 * (c : ℝ) * logWeight p X :=
    le_of_mul_le_mul_left hprod hXpos
  have hfinite : harmonic X ≤ (c : ℝ) * logWeight p X + K :=
    harmonic_le_logWeight p c X₀ hcount X
  have hscaled := mul_le_mul_of_nonneg_left hone hK
  have htotal : harmonic X ≤ B * logWeight p X := by
    dsimp only [B]
    nlinarith
  change B⁻¹ ≤ logWeight p X / harmonic X
  apply (le_div_iff₀ (harmonic_pos (show 1 ≤ X by omega))).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using htotal)

end NaturalLogBridge

/-- Positive lower natural density implies positive lower harmonic density. -/
theorem natural_to_log_transfer : NaturalToLogTransfer := by
  intro p hp
  obtain ⟨c, hc, X₀, hcount⟩ := hp
  refine ⟨(((2 : ℝ) * ((X₀ : ℝ) + c) + 1) * c)⁻¹, ?_, max X₀ (2 * c), ?_⟩
  · have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    positivity
  · intro X hX
    exact NaturalLogBridge.quantitative_transfer p c X₀ hc hcount X hX

end ConditionalClosure
