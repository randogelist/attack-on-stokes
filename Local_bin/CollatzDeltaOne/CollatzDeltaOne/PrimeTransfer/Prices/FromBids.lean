import CollatzDeltaOne.PrimeTransfer.Prices.BidGrid
import CollatzDeltaOne.PrimeTransfer.Prices.Bids
import CollatzDeltaOne.PrimeTransfer.Prices.Assembly

/-! No integrated source or harmonic lower bound is assumed here.
The tickets govern rejection by class, the assembly concerns prefixes,
and visits are supplied separately for each receiver. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

theorem reciprocal_lower {Y R : Finset ℕ} {bid : ℕ → ℕ} {u : ℕ → ℝ}
    (a : Auction Y bid u) (f : Assembly Y bid u R) :
    0.0002824420837 * 3^531 / cost ≤ reciprocal R :=
  (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right a.source_lower (by positivity))
    (show 0 ≤ cost by unfold cost; positivity)).trans (assemble f)

/-- Keep the rational source yield until the final division. -/
theorem sharp_arithmetic :
    (1.54281805130709276 / 2^36840 : ℝ) * width / 2 <
      0.13196807048 * (X0 * s0^32 * 3^531 / cost) / (3*2^65) := by
  norm_num [X0, s0, H0, cost, width]

/-- A finite family of sources, separated receivers, and their visit
witnesses give the price-window floor for ordinary natural density. -/
theorem sharp_from_bids {Y R : Finset ℕ} {bid : ℕ → ℕ} {u : ℕ → ℝ}
    (a : Auction Y bid u) (f : Assembly Y bid u R) (h : VisitInput R) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,_,h₁,hd⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.density
  have hδ : 0 ≤ δ := ge_of_tendsto hd (Eventually.of_forall fun n => by unfold share; positivity)
  have hR : X0 * s0^32 * 3^531 / cost ≤ reciprocal R :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right a.source_exact (by positivity))
      (show 0 ≤ cost by unfold cost; positivity)).trans (assemble f)
  have hf := sharp_arithmetic.trans_le ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 0.13196807048))
      (by positivity : (0:ℝ) ≤ 3*2^65)).trans (of_window hd hδ (visits R h)))
  refine ⟨δ, ?_, h₁, hd⟩
  by_contra! hle
  linarith only [hf, mul_le_mul_of_nonneg_right hle (show 0 ≤ width by unfold width; norm_num)]

theorem from_bids {Y R : Finset ℕ} {bid : ℕ → ℕ} {u : ℕ → ℝ}
    (a : Auction Y bid u) (f : Assembly Y bid u R) (h : VisitInput R) :
    ∃ δ : ℝ, 1.54281805 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hr⟩ := sharp_from_bids a f h
  exact ⟨δ, lt_trans (div_lt_div_of_pos_right
    (show (1.54281805:ℝ) < 1.54281805130709276 by norm_num) (by positivity : (0:ℝ) < 2^36840)) hl, hr⟩

#print axioms sharp_from_bids
#print axioms reciprocal_lower
#print axioms from_bids

end CollatzDeltaOne.PrimeTransfer.Prices
end
