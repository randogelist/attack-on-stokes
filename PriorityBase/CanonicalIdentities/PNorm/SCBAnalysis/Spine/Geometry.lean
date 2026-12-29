import PNorm.SCBAnalysis.Spine.Foundation

/-!
# Geometric charging of the height cells

This is the arithmetic mean step of BX74. Each dyadic shell becomes eligible
at a start cell. Its contribution then decays with the cube root of the
height ratio. The cell set need not be an interval.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace PNorm.SCBAnalysis

def charge (r : ℝ) (start : ℕ) (amount : ℝ) (i : ℕ) : ℝ :=
  if start ≤ i then amount * r ^ (i - start) else 0

theorem charge_nonneg {r amount : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ amount)
    (start i : ℕ) : 0 ≤ charge r start amount i := by
  unfold charge
  split
  · exact mul_nonneg ha (pow_nonneg hr _)
  · exact le_rfl

/-- Sum a delayed geometric contribution using a telescoping identity.
The unused tail and omitted indices both have nonnegative mass. -/
theorem charge_sum_le (cells : Finset ℕ) (start : ℕ) (r amount : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (ha : 0 ≤ amount) :
    ∑ i ∈ cells, charge r start amount i ≤ amount / (1 - r) := by
  have step (i : ℕ) :
      charge r start amount i * (1 - r) + amount * r ^ (i + 1 - start) =
        amount * r ^ (i - start) := by
    by_cases h : start ≤ i
    · rw [charge, if_pos h, show i + 1 - start = i - start + 1 by omega, pow_succ]
      ring
    · rw [charge, if_neg h, show i + 1 - start = 0 by omega,
        show i - start = 0 by omega]
      simp
  have telescope (n : ℕ) :
      (∑ i ∈ Finset.range n, charge r start amount i) * (1 - r) +
        amount * r ^ (n - start) = amount := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, step n]
      exact ih
  let n := cells.sup (fun i : ℕ => i) + 1
  have hsub : cells ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun j : ℕ => j) hi))
  calc
    ∑ i ∈ cells, charge r start amount i ≤
        ∑ i ∈ Finset.range n, charge r start amount i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => charge_nonneg hr ha start i)
    _ ≤ amount / (1 - r) := by
      apply (le_div_iff₀ (sub_pos.mpr hr1)).2
      exact (le_add_of_nonneg_right (mul_nonneg ha (pow_nonneg hr (n - start)))).trans
        (telescope n).le

/-- For the maximizing shell in (208) use R for its current scale ratio
and R₀ for its ratio at first eligibility. The threshold supplies the
peak bound when K cubed dominates the inverse threshold. -/
theorem charge_of_cubic {i j : ℕ} {A D K r R R₀ : ℝ}
    (hstart : j ≤ i) (hr : 0 ≤ r) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hpeak : R₀ ≤ K ^ 3 * D) (hdecay : R ≤ R₀ * (r ^ (i - j)) ^ 3)
    (hcube : (A - 1) ^ 3 ≤ R * D ^ 2) :
    A ≤ 1 + charge r j (K * D) i := by
  rw [charge, if_pos hstart]
  let t := K * D * r ^ (i - j)
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg hK hD) (pow_nonneg hr _)
  have h3 : (A - 1) ^ 3 ≤ t ^ 3 := by
    calc
      (A - 1) ^ 3 ≤ R * D ^ 2 := hcube
      _ ≤ (K ^ 3 * D * (r ^ (i - j)) ^ 3) * D ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hdecay.trans (mul_le_mul_of_nonneg_right hpeak
            (pow_nonneg (pow_nonneg hr _) _))) (sq_nonneg _)
      _ = t ^ 3 := by
        dsimp [t]
        ring
  change A ≤ 1 + t
  by_contra hn
  have hgap : 0 < A - 1 - t := by linarith
  have ha : 0 < A - 1 := by linarith
  have hpos : 0 < (A - 1) ^ 3 - t ^ 3 := by
    rw [show (A - 1) ^ 3 - t ^ 3 =
      (A - 1 - t) ^ 3 + 3 * t * (A - 1) * (A - 1 - t) by ring]
    exact add_pos_of_pos_of_nonneg (pow_pos hgap _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) ha.le) hgap.le)
  exact (not_lt_of_ge h3) (sub_pos.mp hpos)

/-- Summing the pointwise geometric majorant yields a single shell sum. -/
theorem charge_sum_bound (cells shells : Finset ℕ) (A D : ℕ → ℝ)
    (start : ℕ → ℕ) (r K : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hD : ∀ p ∈ shells, 0 ≤ D p)
    (hA : ∀ i ∈ cells, A i ≤ 1 + ∑ p ∈ shells, charge r (start p) (K * D p) i) :
    ∑ i ∈ cells, A i ≤ (cells.card : ℝ) + (K / (1 - r)) * ∑ p ∈ shells, D p := by
  calc
    ∑ i ∈ cells, A i ≤
        ∑ i ∈ cells, (1 + ∑ p ∈ shells, charge r (start p) (K * D p) i) :=
      Finset.sum_le_sum hA
    _ = (cells.card : ℝ) + ∑ p ∈ shells, ∑ i ∈ cells,
          charge r (start p) (K * D p) i := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp
    _ ≤ (cells.card : ℝ) + ∑ p ∈ shells, (K * D p) / (1 - r) := by
      apply add_le_add le_rfl
      exact Finset.sum_le_sum fun p hp =>
        charge_sum_le cells (start p) r (K * D p) hr hr1 (mul_nonneg hK (hD p hp))
    _ = (cells.card : ℝ) + (K / (1 - r)) * ∑ p ∈ shells, D p := by
      rw [Finset.mul_sum]
      apply congrArg (fun x : ℝ => (cells.card : ℝ) + x)
      refine Finset.sum_congr rfl ?_
      intro p _
      ring

/-- One eligible maximizing shell per cell suffices. The first alternative
also covers the empty maximum in (208). -/
theorem charge_sum_bound_of_witness (cells shells : Finset ℕ) (A D : ℕ → ℝ)
    (start : ℕ → ℕ) (r K : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hD : ∀ p ∈ shells, 0 ≤ D p)
    (hA : ∀ i ∈ cells, A i ≤ 1 ∨
      ∃ p ∈ shells, A i ≤ 1 + charge r (start p) (K * D p) i) :
    ∑ i ∈ cells, A i ≤ (cells.card : ℝ) + (K / (1 - r)) * ∑ p ∈ shells, D p := by
  apply charge_sum_bound cells shells A D start r K hr hr1 hK hD
  intro i hi
  have hpos : ∀ p ∈ shells, 0 ≤ charge r (start p) (K * D p) i :=
    fun p hp => charge_nonneg hr (mul_nonneg hK (hD p hp)) (start p) i
  rcases hA i hi with h | ⟨p, hp, h⟩
  · exact h.trans (le_add_of_nonneg_right (Finset.sum_nonneg hpos))
  · exact h.trans (add_le_add le_rfl (Finset.single_le_sum hpos hp))

end PNorm.SCBAnalysis
end
