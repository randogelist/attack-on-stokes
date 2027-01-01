import CollatzDeltaOne.PrimeTransfer.Prices.Tickets

/-!
Split each of the 34 bands according to the first successful bid.
The differences of consecutive exposed lengths are the measures of
the pieces. Finite summation by parts avoids any approximation by
a mesh in the rejection variable.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

private theorem abel (n : ℕ) (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g n = 0) :
    ∑ j ∈ range n, (f (j+1) - f j) * g j =
      ∑ j ∈ range n, (g j - g (j+1)) * f (j+1) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j ∈ range n, (f (j+1)*g (j+1) - f j*g j) :=
      sum_congr rfl fun _ _ => by ring
    _ = 0 := by
      rw [sum_range_sub (fun j => f j * g j)]
      simp [hf,hg]

private theorem cash (n : ℕ) (Y : Finset ℕ) (bid : ℕ → ℕ) (u : ℕ → ℝ)
    (hu : u n = 0) (hbid : ∀ y ∈ Y, bid y < n) :
    ∑ j ∈ range n, (u j ^ 33 - u (j+1) ^ 33) * accepted Y bid (j+1) =
      ∑ y ∈ Y, sourceMass y * u (bid y) ^ 33 := by
  have ha : accepted Y bid 0 = 0 := by simp [accepted]
  rw [← abel n (accepted Y bid) (fun j => (u j)^33) ha (by simp [hu])]
  unfold accepted
  simp only [← sum_sub_distrib, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y hy
  calc
    _ = ∑ j ∈ range n, if j = bid y then sourceMass y * u j ^ 33 else 0 := by
      refine sum_congr rfl ?_
      intro j _
      rcases lt_trichotomy j (bid y) with h | h | h
      · simp [h.ne, show ¬ bid y < j+1 by omega, not_lt.mpr h.le]
      · subst j
        simp
      · simp [h.ne', h, show bid y < j+1 by omega]
    _ = _ := by simp [hbid y hy]

/-- At time j the successful sources have bid index strictly below j.
Index zero on the discount sequence is the first actual bid. Append a
zero-discount bid for unserved sources. This makes the partition exact
even when some of the last exceptional classes never disappear. -/
structure Auction (Y : Finset ℕ) (bid : ℕ → ℕ) (u : ℕ → ℝ) where
  n : ℕ
  p : ℕ → ℝ
  t : Band → ℕ → ℝ
  last : ∀ y ∈ Y, bid y < n
  first : X0 ≤ p 0
  final : p n = 0
  stop : u n = 0
  nonneg : ∀ j ∈ range n, 0 ≤ u j
  falling : ∀ j ∈ range n, u (j+1) ≤ u j
  nested : ∀ j ∈ range n, p (j+1) ≤ p j
  positive : ∀ j ∈ range n, 0 ≤ p (j+1)
  total : ∀ i, 0.00057507103 ≤ ∑ y ∈ Y, t i y
  point : ∀ i, ∀ y ∈ Y, t i y ≤ C0 i * sourceMass y
  lost : ∀ j ∈ range n, ∀ i,
    (∑ y ∈ Y, if bid y < j+1 then 0 else t i y) ≤ D0 i * p (j+1) / 768
  budget : ∑ j ∈ range n, (u j - u (j+1)) * p (j+1) ≤ (u 0 - 1) * X0

namespace Auction

variable {Y : Finset ℕ} {bid : ℕ → ℕ} {u : ℕ → ℝ} (a : Auction Y bid u)

def part (j : ℕ) (i : Band) : ℝ := exposed w0 (a.p (j+1)) i - exposed w0 (a.p j) i

theorem part_nonneg (j : ℕ) (hj : j ∈ range a.n) (i : Band) : 0 ≤ a.part j i :=
  sub_nonneg.mpr (exposed_anti w0 (a.nested j hj) i)

theorem part_sum (i : Band) : ∑ j ∈ range a.n, a.part j i = w0 i := by
  have hz := exposed_top (fun l => (w0_pos l).le) (sum_w0.trans_le a.first) i
  unfold part
  rw [sum_range_sub (fun j => exposed w0 (a.p j) i), a.final, exposed_zero
    (fun l => (w0_pos l).le), hz, sub_zero]

theorem band_bounds (j : ℕ) (hj : j ∈ range a.n) :
    X0 - a.p (j+1) ≤ ∑ i, exposed w0 (a.p (j+1)) i ∧
    ∑ i, b0 i * exposed w0 (a.p (j+1)) i ≤ accepted Y bid (j+1) :=
  ticket_bound Y bid _ (a.positive j hj) a.t a.total a.point (a.lost j hj)

theorem volume :
    X0 ≤ ∑ j ∈ range a.n, ∑ i, a.part j i * u j := by
  let f (j : ℕ) := ∑ i, exposed w0 (a.p j) i
  have hf : f 0 = 0 := by
    simp [f, exposed_top (fun l => (w0_pos l).le) (sum_w0.trans_le a.first)]
  have he : ∑ j ∈ range a.n, (u j - u (j+1)) = u 0 := by
    have hh := sum_range_sub u a.n
    rw [a.stop] at hh
    simp only [sum_sub_distrib] at hh ⊢
    linarith only [hh]
  calc
    _ ≤ ∑ j ∈ range a.n, (u j - u (j+1)) * (X0 - a.p (j+1)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, he]
      linarith only [a.budget]
    _ ≤ ∑ j ∈ range a.n, (u j - u (j+1)) * f (j+1) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (a.band_bounds j hj).1
        (sub_nonneg.mpr (a.falling j hj))
    _ = _ := by
      rw [← abel a.n f u hf a.stop]
      simp only [part, f, ← sum_sub_distrib, sum_mul]

theorem payout :
    (∑ j ∈ range a.n, ∑ i, a.part j i * (b0 i * (u j)^33)) ≤
      ∑ y ∈ Y, sourceMass y * (u (bid y))^33 := by
  let f (j : ℕ) := ∑ i, b0 i * exposed w0 (a.p j) i
  have hf : f 0 = 0 := by
    simp [f, exposed_top (fun l => (w0_pos l).le) (sum_w0.trans_le a.first)]
  rw [← cash a.n Y bid u a.stop a.last]
  calc
    _ = ∑ j ∈ range a.n, (f (j+1) - f j) * (u j)^33 := by
      refine sum_congr rfl ?_
      intro j _
      simp only [f, ← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun i _ => by unfold part; ring
    _ = ∑ j ∈ range a.n, (u j ^ 33 - u (j+1) ^ 33) * f (j+1) :=
      abel a.n f (fun j => (u j)^33) hf (by simp [a.stop])
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro j hj
      have hnext : 0 ≤ u (j+1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt (mem_range.mp hj)) with h | h
        · exact a.nonneg _ (mem_range.mpr h)
        · exact ((congrArg u h).trans a.stop).ge
      exact mul_le_mul_of_nonneg_left (a.band_bounds j hj).2
        (sub_nonneg.mpr (pow_le_pow_left₀ hnext (a.falling j hj) 33))

include a in
/-- Simultaneous source caps and one finite rejection budget suffice.
No integration or asymptotic finite-grid approximation is needed here. -/
theorem source_exact :
    X0 * s0^32 ≤ ∑ y ∈ Y, sourceMass y * (u (bid y))^33 := by
  let I := range a.n ×ˢ (univ : Finset Band)
  have hc : ∑ j ∈ range a.n, ∑ i, a.part j i * v0 i ≤ H0 := by
    rw [sum_comm]
    simp only [← sum_mul, a.part_sum]
    exact sum_wv0
  have paid := layers I (fun l => a.part l.1 l.2) (fun l => u l.1)
    (fun l => v0 l.2) (fun l => b0 l.2) s0_pos X0_eq
    (fun l hl => a.part_nonneg l.1 (mem_product.mp hl).1 l.2)
    (fun l hl => a.nonneg l.1 (mem_product.mp hl).1)
    (fun l _ => v0_pos l.2) (fun l _ => b0_bound l.2)
    (by unfold I; rw [sum_product]; exact hc)
    (by unfold I; rw [sum_product]; exact a.volume)
  unfold I at paid
  rw [sum_product] at paid
  exact paid.trans a.payout

include a in
theorem source_lower :
    0.0002824420837 ≤ ∑ y ∈ Y, sourceMass y * (u (bid y))^33 :=
  yield_lower.trans a.source_exact

end Auction

#print axioms Auction.source_lower

end CollatzDeltaOne.PrimeTransfer.Prices
end
