import CollatzDeltaOne.PrimeTransfer.Prices.Bids
import CollatzDeltaOne.PrimeTransfer.Prices.BidGrid

/-! Reject sources by their ternary residue. The original shell
calculation controls one class at a time. This gives the loss term
of the auction at every bid, including the zero-discount endpoint. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def modulus : ℕ := 3^8972

def reject (B : Finset ℕ) : ℝ :=
  2^762 * (3 * (B.card:ℝ)) / (2 * (3:ℝ)^8972)

theorem reject_nonneg (B : Finset ℕ) : 0 ≤ reject B := by unfold reject; positivity

theorem reject_mono {A B : Finset ℕ} (h : A ⊆ B) : reject A ≤ reject B := by
  unfold reject
  have hh : (A.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card h
  gcongr

structure Ridge (Y : Finset ℕ) where
  ticket : Band → ℕ → ℝ
  pos : ∀ i, ∀ y ∈ Y, 0 ≤ ticket i y
  total : ∀ i, 0.00057507103 ≤ ∑ y ∈ Y, ticket i y
  point : ∀ i, ∀ y ∈ Y, ticket i y ≤ C0 i * sourceMass y
  residue : ∀ i (r : ℕ),
    (∑ y ∈ Y, if y % modulus = r then ticket i y else 0) ≤
      D0 i * 2^753 / (3:ℝ)^8972

theorem Ridge.rejected {Y : Finset ℕ} (a : Ridge Y)
    {B : Finset ℕ} {j : ℕ} {bid : ℕ → ℕ}
    (h : ∀ y ∈ Y, j ≤ bid y → y % modulus ∈ B) (i : Band) :
    (∑ y ∈ Y, if bid y < j then 0 else a.ticket i y) ≤ D0 i * reject B / 768 := by
  calc
    _ ≤ ∑ y ∈ Y, ∑ r ∈ B, if y % modulus = r then a.ticket i y else 0 := by
      refine sum_le_sum ?_
      intro y hy
      by_cases hj : bid y < j
      · rw [if_pos hj]
        exact sum_nonneg fun r _ => by split <;> first | exact a.pos i y hy | exact le_rfl
      · simp [hj, h y hy (le_of_not_gt hj)]
    _ = ∑ r ∈ B, ∑ y ∈ Y, if y % modulus = r then a.ticket i y else 0 := sum_comm
    _ ≤ ∑ _r ∈ B, D0 i * 2^753 / (3:ℝ)^8972 :=
      sum_le_sum fun r _ => a.residue i r
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, reject, show (762:ℕ) = 753 + 9 by decide, pow_add]
      ring

/-- Data of the last family of nested exceptional classes. At bid
j+1 the successful sources have indices strictly below j+1. -/
structure LastStage (B : ℕ → Finset ℕ) (r : ℝ) (k : ℕ) where
  first : X0 ≤ reject (B 0)
  nested : ∀ j, B (j+1) ⊆ B j
  ratio : r = 1 + 1/262144
  hG : ℝ
  pos : 0 < hG
  V : ℕ → ℝ
  f : ℕ → ℝ
  zero : V 0 = 0
  one : V 1 = 0
  step : ∀ j : ℕ, 1 ≤ j → j < k → V (j+1) ≤ (262144*V j + X0)/(262144+1)
  slack : (f k)^2 < hG * V k
  paid : ∀ n : ℕ,
    (∑ j ∈ range n, bidWeight r (j+1) * reject (B (j+1))) ≤ (f k)^2/hG

/-- Truncate the geometric discounts at n. The last, zero-weight
index absorbs all sources which have not yet been covered. -/
def discount (r : ℝ) (k n j : ℕ) : ℝ :=
  if j < n then r^(k-1) * (r⁻¹)^j else 0

def truncation (B : ℕ → Finset ℕ) (n j : ℕ) : Finset ℕ := if j ≤ n then B j else ∅

namespace LastStage

variable {B : ℕ → Finset ℕ} {r : ℝ} {k : ℕ} (a : LastStage B r k)

include a in
theorem gt_one : 1 < r := by rw [a.ratio]; norm_num

theorem terminal :
    a.f k ^ 2 / a.hG < X0 * (1-(r^(k-1))⁻¹) :=
  terminal_price (by norm_num : (0:ℝ) < 262144) a.ratio a.pos
    (by have := terminal_steps a.zero a.one a.slack; omega)
    a.one a.step a.slack le_rfl

theorem horizon :
    ∃ n : ℕ, 0 < n ∧ a.f k ^ 2 / a.hG + (r⁻¹)^n * reject (B 0) ≤
      X0 * (1-(r^(k-1))⁻¹) := by
  have hr := a.gt_one
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hr.le)) (inv_lt_one_of_one_lt₀ hr)
  have he := (hlim.mul_const (reject (B 0))).const_add (a.f k ^ 2 / a.hG)
  rw [zero_mul, add_zero] at he
  obtain ⟨n,hn,hh⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (Iio_mem_nhds a.terminal))).exists
  exact ⟨n,hn,le_of_lt hh⟩

private theorem decays {r : ℝ} (hr : 1 < r) (k n j : ℕ) :
    discount r k n (j+1) ≤ discount r k n j := by
  have hp := zero_lt_one.trans hr
  unfold discount
  by_cases h : j+1 < n
  · rw [if_pos h, if_pos (by omega : j < n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (inv_lt_one_of_one_lt₀ hr).le
  · rw [if_neg h]
    split <;> positivity

private theorem truncated_budget (n : ℕ)
    (hn : a.f k ^ 2 / a.hG + (r⁻¹)^n * reject (B 0) ≤ X0 * (1-(r^(k-1))⁻¹)) :
    ∑ j ∈ range (n+2), (discount r k (n+1) j - discount r k (n+1) (j+1)) *
        reject (truncation B (n+1) (j+1)) ≤
      (discount r k (n+1) 0 - 1) * X0 := by
  have hr := zero_lt_one.trans a.gt_one
  have hB (i : ℕ) : B i ⊆ B 0 := by
    induction i with
    | zero => exact Subset.rfl
    | succ i ih => exact Subset.trans (a.nested i) ih
  have hp := mul_le_mul_of_nonneg_left (reject_mono (hB (n+1)))
    (show (0:ℝ) ≤ (r⁻¹)^n by positivity)
  have he := (add_le_add (a.paid n) hp).trans hn
  have hscale := terminal_scale (k := k) hr he
  rw [sum_range_succ, sum_range_succ]
  have hi :
      ∑ j ∈ range n, (discount r k (n+1) j - discount r k (n+1) (j+1)) *
        reject (truncation B (n+1) (j+1)) =
      r^(k-1) * ∑ j ∈ range n, bidWeight r (j+1) * reject (B (j+1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have hh := mem_range.mp hj
    rw [truncation, if_pos (by omega : j+1 ≤ n+1), discount,
      if_pos (by omega : j < n+1), discount, if_pos (by omega : j+1 < n+1),
      bidWeight_succ hr, pow_succ (r⁻¹)]
    ring
  rw [hi]
  simp [discount, truncation]
  rw [inv_pow] at hscale
  linarith only [hscale]

include a in
theorem finite {Y : Finset ℕ} (source : Ridge Y) :
    ∃ n : ℕ, 0 < n ∧ ∀ bid : ℕ → ℕ, (∀ y ∈ Y, bid y ≤ n) →
      (∀ j < n, ∀ y ∈ Y, j+1 ≤ bid y → y % modulus ∈ B (j+1)) →
      Nonempty (Auction Y bid (discount r k n)) := by
  obtain ⟨n,_,hn⟩ := a.horizon
  have hr := zero_lt_one.trans a.gt_one
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  intro bid hbid hbad
  refine ⟨{
    n := n+2
    p := fun j => reject (truncation B (n+1) j)
    t := source.ticket
    last := fun y hy => Nat.lt_succ_of_le (hbid y hy)
    first := by simpa [truncation] using a.first
    final := by simp [truncation, reject]
    stop := by simp [discount]
    nonneg := fun j _ => by unfold discount; split <;> positivity
    falling := fun j _ => decays a.gt_one _ _ _
    nested := ?_
    positive := fun _ _ => reject_nonneg _
    total := source.total
    point := source.point
    lost := ?_
    budget := a.truncated_budget n hn
  }⟩
  · intro j hj
    apply reject_mono
    unfold truncation
    by_cases h : j+1 ≤ n+1
    · rw [if_pos h, if_pos (by omega : j ≤ n+1)]
      exact a.nested j
    · rw [if_neg h]
      exact empty_subset _
  · intro j hj i
    apply source.rejected
    intro y hy hb
    have he := hbid y hy
    rw [truncation, if_pos (by omega : j+1 ≤ n+1)]
    exact hbad j (by omega) y hy hb

end LastStage

#print axioms Ridge.rejected
#print axioms LastStage.finite

end CollatzDeltaOne.PrimeTransfer.Prices
end
