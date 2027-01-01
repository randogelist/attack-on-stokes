import CollatzDeltaOne.PrimeTransfer.Prices.Exposure
import CollatzDeltaOne.PrimeTransfer.Prices.Quotes
import CollatzDeltaOne.PrimeTransfer.Prices.Visits

/-! Apply the 34 simultaneous source caps at a single bid. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def sourceMass (y : ℕ) : ℝ := 2^753 / (y:ℝ)

def accepted (Y : Finset ℕ) (bid : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑ y ∈ Y, if bid y < j then sourceMass y else 0

/-- Tickets may depend on the chosen cap. The actual covered mass does not. -/
theorem ticket_bound (Y : Finset ℕ) (bid : ℕ → ℕ) (j : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (t : Band → ℕ → ℝ)
    (ht : ∀ i, 0.00057507103 ≤ ∑ y ∈ Y, t i y)
    (hcap : ∀ i, ∀ y ∈ Y, t i y ≤ C0 i * sourceMass y)
    (hloss : ∀ i, (∑ y ∈ Y, if bid y < j then 0 else t i y) ≤ D0 i * p / 768) :
    X0 - p ≤ ∑ i, exposed w0 p i ∧
      ∑ i, b0 i * exposed w0 p i ≤ accepted Y bid j := by
  rw [← sum_w0]
  have hz : 0 ≤ accepted Y bid j := by
    unfold accepted
    refine sum_nonneg ?_
    intro y _
    unfold sourceMass
    split <;> positivity
  refine cut_bounds (fun i => (w0_pos i).le) C0_pos b0_eq line0 hp hz ?_
  intro i
  apply (ht i).trans
  refine le_trans ?_ (add_le_add le_rfl (hloss i))
  rw [accepted, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y hy => by split <;> simp [hcap i y hy]

#print axioms ticket_bound

end CollatzDeltaOne.PrimeTransfer.Prices
end
