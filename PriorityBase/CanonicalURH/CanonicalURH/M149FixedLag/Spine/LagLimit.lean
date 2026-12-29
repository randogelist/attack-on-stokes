import Mathlib

/-!
# Fixed lag limits for the finite cost in (607)

The zero-based index `k` represents lag `k+1` in (621). The row `p n`
has its first `n` entries in the cost. The residual limit and tightness
are hypotheses. The analytic assertion (620) is outside this module.
-/

set_option autoImplicit false
noncomputable section

namespace UniversalRHTransfer.FixedLag

open Filter

/-- Every fixed lag tends to zero. -/
def LagZero (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ k, Tendsto (fun n => p n k) atTop (nhds 0)

/-- Uniformly small squared tails on all sufficiently late rows. -/
def Tight (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    (∑ k ∈ Finset.range n \ Finset.range K, (p n k) ^ 2) < ε

/-- Squared lag cost plus the given residual cost. -/
def lagCost (p : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, (p n k) ^ 2) + r n

/-- Embedding each finite row in the common sequence space. -/
def ZeroExtended (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ n k, n ≤ k → p n k = 0

/-- Cauchy bound for squared distances, summed through the longer row. -/
def RowCauchy (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, m ≤ n →
    (∑ k ∈ Finset.range n, (p n k - p m k) ^ 2) < ε

/-- Strong convergence expressed by uniform bounds on finite squared distances. -/
def StrongLimit (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ K : ℕ,
    (∑ k ∈ Finset.range K, (p n k - q k) ^ 2) < ε

theorem rowCauchy_of_strongLimit (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hs : StrongLimit p q) : RowCauchy p := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hm' := hN m hm n
  have hn' := hN n (hm.trans hn) n
  calc
    (∑ k ∈ Finset.range n, (p n k - p m k) ^ 2)
        ≤ ∑ k ∈ Finset.range n,
            (2 * (p n k - q k) ^ 2 + 2 * (p m k - q k) ^ 2) := by
      apply Finset.sum_le_sum
      intro k _
      nlinarith only [sq_nonneg ((p n k - q k) + (p m k - q k))]
    _ < ε := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hm', hn']

/-- Freeze the earlier row at the Cauchy cutoff. Its entire tail is zero. -/
theorem tight_of_rowCauchy (p : ℕ → ℕ → ℝ)
    (hz : ZeroExtended p) (hc : RowCauchy p) : Tight p := by
  intro ε hε
  obtain ⟨K, hK⟩ := hc ε hε
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  calc
    (∑ k ∈ Finset.range n \ Finset.range K, (p n k) ^ 2)
        = ∑ k ∈ Finset.range n \ Finset.range K, (p n k - p K k) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hge : K ≤ k :=
        le_of_not_gt (fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr h))
      rw [hz K k hge, sub_zero]
    _ ≤ ∑ k ∈ Finset.range n, (p n k - p K k) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hk => (Finset.mem_sdiff.mp hk).1) (fun _ _ _ => sq_nonneg _)
    _ < ε := hK K le_rfl n hn

theorem tight_of_strongLimit (p : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hz : ZeroExtended p) (hs : StrongLimit p q) : Tight p :=
  tight_of_rowCauchy p hz (rowCauchy_of_strongLimit p q hs)

/-- A fixed finite prefix has vanishing energy when all its lags vanish. -/
theorem prefix_zero_of_lagZero (p : ℕ → ℕ → ℝ) (hp : LagZero p) (K : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range K, (p n k) ^ 2) atTop (nhds 0) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | succ K ih =>
    have hk : Tendsto (fun n => (p n K) ^ 2) atTop (nhds 0) := by
      simpa only [pow_two, zero_mul] using (hp K).mul (hp K)
    simpa only [Finset.sum_range_succ, add_zero] using ih.add hk

/-- No tail assumption is needed to deduce vanishing of one coordinate. -/
theorem lagZero_of_lagCost_zero (p : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (nhds 0))
    (hc : Tendsto (lagCost p r) atTop (nhds 0)) : LagZero p := by
  have hs := hc.sub hr
  rw [sub_zero, Metric.tendsto_nhds] at hs
  intro k
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs (ε ^ 2) (pow_pos hε 2), eventually_ge_atTop (k + 1)] with n hn hkn
  change dist (lagCost p r n - r n) (0 : ℝ) < ε ^ 2 at hn
  rw [Real.dist_eq, sub_zero, lagCost, add_sub_cancel_right] at hn
  have hle : (p n k) ^ 2 ≤ ∑ i ∈ Finset.range n, (p n i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (p n i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hkn)
  have hlt : (p n k) ^ 2 < ε ^ 2 := lt_of_le_of_lt (hle.trans (le_abs_self _)) hn
  change dist (p n k) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero]
  apply lt_of_not_ge
  intro h
  have hsq := pow_le_pow_left₀ hε.le h 2
  rw [sq_abs] at hsq
  exact (not_le_of_gt hlt) hsq

/-- The moving energy vanishes by splitting off a fixed prefix and a tight tail. -/
theorem energy_zero_of_lagZero (p : ℕ → ℕ → ℝ) (ht : Tight p) (hp : LagZero p) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, (p n k) ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := ht (ε / 2) (half_pos hε)
  have hf := prefix_zero_of_lagZero p hp K
  rw [Metric.tendsto_nhds] at hf
  filter_upwards [hK, eventually_ge_atTop K, hf (ε / 2) (half_pos hε)] with n hn hkn hf'
  change dist (∑ k ∈ Finset.range K, (p n k) ^ 2) (0 : ℝ) < ε / 2 at hf'
  rw [Real.dist_eq, sub_zero] at hf'
  have hg : (∑ k ∈ Finset.range K, (p n k) ^ 2) < ε / 2 :=
    lt_of_le_of_lt (le_abs_self _) hf'
  have hsplit :
      (∑ k ∈ Finset.range n \ Finset.range K, (p n k) ^ 2) +
        (∑ k ∈ Finset.range K, (p n k) ^ 2) =
        ∑ k ∈ Finset.range n, (p n k) ^ 2 :=
    Finset.sum_sdiff (Finset.range_mono hkn)
  have hnn : 0 ≤ ∑ k ∈ Finset.range n, (p n k) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change dist (∑ k ∈ Finset.range n, (p n k) ^ 2) (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hsplit]
  exact (add_lt_add hn hg).trans_eq (add_halves ε)

/-- The abstract fixed-lag criterion with the two analytic inputs explicit. -/
theorem lagCost_zero_iff (p : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (ht : Tight p) (hr : Tendsto r atTop (nhds 0)) :
    Tendsto (lagCost p r) atTop (nhds 0) ↔ LagZero p := by
  refine ⟨lagZero_of_lagCost_zero p r hr, ?_⟩
  intro hp
  have h := (energy_zero_of_lagZero p ht hp).add hr
  rw [add_zero] at h
  exact h

end UniversalRHTransfer.FixedLag

end
