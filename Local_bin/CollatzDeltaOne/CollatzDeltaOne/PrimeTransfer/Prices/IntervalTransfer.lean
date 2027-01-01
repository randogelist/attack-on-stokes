import CollatzDeltaOne.PrimeTransfer.Prices.Starts

/-!
Interval count to ordinary density. The deadline count below uses
Rahil Banthia's D37Statement (collatz-density-local, Apache 2.0,
4054f88bfe7775b873b2da95805eb8a397bfb1f9), with CollatzDensity.C for
the identical ordinary step. The finite estimate is an explicit input.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices.Intervals
open Filter Finset Topology CollatzDensity
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def fast (N : ℕ) : Finset ℕ :=
  (range N).filter fun x => N < 3*x ∧ Odd x ∧
    ∃ t ≤ ⌊(10.42818 : ℝ) * Real.log x⌋₊, C^[t] x = 1 ∧
      (∀ i < t, C^[i] x ≠ 1) ∧
      #{i ∈ range t | Odd (C^[i] x)} ≤ ⌊(3.47606 : ℝ) * Real.log x⌋₊

def D (N : ℕ) : ℕ := (fast N).card

private theorem agrees (t x : ℕ) : ordinaryOrbit t x = C^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ordinaryOrbit, ih, Function.iterate_succ_apply']

theorem interval_count (n : ℕ) :
    D (6*n) + (oddHits n).card ≤ (oddHits (3*n)).card := by
  have hf (x : ℕ) (hx : x ∈ fast (6*n)) :
      2*n < x ∧ x ∈ oddHits (3*n) := by
    obtain ⟨hl,hh,⟨j,hj⟩,t,_,he,_⟩ := mem_filter.mp hx
    have hu := mem_range.mp hl
    have hp : hit x := ⟨by omega,t,(agrees t x).trans he⟩
    exact ⟨by omega, (mem_oddHits _ _).mpr ⟨by omega,hp,by omega⟩⟩
  have hd : Disjoint (fast (6*n)) (oddHits n) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge ((mem_oddHits _ _).mp hy).1) (hf x hx).1
  have hs : fast (6*n) ∪ oddHits n ⊆ oddHits (3*n) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (hf x h).2
    · obtain ⟨hu,hh,ho⟩ := (mem_oddHits _ _).mp h
      exact (mem_oddHits _ _).mpr ⟨by omega,hh,ho⟩
  rw [D, ← card_union_of_disjoint hd]
  exact card_le_card hs

/-- At each multiple of six the interval count yields a lower
bound on a combination of odd counts tending to the density. -/
theorem normalized {n : ℕ} (hn : 0 < n) :
    3 * ((D (6*n) : ℝ) / (6*n)) ≤ 3 * oddShare (3*n) - oddShare n := by
  have hi : (D (6*n):ℝ) + (oddHits n).card ≤ (oddHits (3*n)).card := by
    exact_mod_cast interval_count n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := oddShare_mul (show 0 < 3*n by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h, oddShare_mul hn, hi]

theorem interval_limit {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    Tendsto (fun n => 3 * oddShare (3*n) - oddShare n) atTop (𝓝 δ) := by
  have ht (a : ℕ) (ha : 0 < a) : Tendsto (fun n : ℕ => a*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ a*n by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ a from ha)) tendsto_id
  have h : Tendsto oddShare atTop (𝓝 (δ/2)) := by
    have hs := (hd.comp (ht 2 (by decide))).sub (hd.div_const 2)
    rw [show δ - δ / 2 = δ / 2 by ring] at hs
    exact hs
  have hs := ((h.comp (ht 3 (by decide))).const_mul 3).sub h
  rw [show 3 * (δ/2) - δ/2 = δ by ring] at hs
  exact hs

theorem transfer {p : ℕ} (count : ∀ N : ℕ, 4 ≤ N → N ≤ 2^p * D N) :
    ∃ δ : ℝ, 3 / (2:ℝ)^p ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.density
  refine ⟨δ, ?_, hu, hd⟩
  apply ge_of_tendsto (interval_limit hd)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans ?_ (normalized hn)
  have hc : (6:ℝ)*n ≤ (2:ℝ)^p * D (6*n) := by
    exact_mod_cast count (6*n) (by omega)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hc]

/-- Supply the first projection of CollatzInterval.fast_count. -/
theorem from_fast_count (count : ∀ N : ℕ, 4 ≤ N → N ≤ 2^38053 * D N) :
    ∃ δ : ℝ, 3 / (2:ℝ)^38053 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) :=
  transfer count

#print axioms normalized
#print axioms interval_limit
#print axioms from_fast_count
end CollatzDeltaOne.PrimeTransfer.Prices.Intervals
end
