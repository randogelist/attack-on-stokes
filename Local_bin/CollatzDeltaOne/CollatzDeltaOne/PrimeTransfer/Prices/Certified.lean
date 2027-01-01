import CollatzDeltaOne.PrimeTransfer.Prices.FromBids
import CollatzDeltaOne.PrimeTransfer.Prices.Residues
import CollatzDeltaOne.PrimeTransfer.Prices.Ledger

/-!
Interface to the unformalized geometric and analytic constructions.
The hypotheses are local to the source family, the last stage, and
the forecast for each receiver. A finite horizon is chosen internally.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def Projected (r : ℕ) : Prop :=
  ∃ a : Transport, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∃ (S : Finset ℕ) (w : ℕ → ℝ),
      a.M 246 / a.gamma - a.loss - ε ≤ (3 * 2^65) * (∑ x ∈ S, w x) ∧
      ∀ x ∈ S, CollatzDensity.Predecessor r x ∧ x % 2 = 1 ∧
        (9/8 : ℝ) * r < w x * N ∧ w x * N ≤ (9/4 : ℝ) * r ∧
        ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (r : ℝ) = w x * x + θ

structure Forecast (R : Finset ℕ) : Prop where
  receivers : ∀ r ∈ R, 2^57 ≤ r ∧ hit r
  separate : ∀ r ∈ R, ∀ s ∈ R, CollatzDensity.Predecessor s r → r = s
  projected : ∀ r ∈ R, Projected r

theorem Forecast.visits_input {R : Finset ℕ} (h : Forecast R) : VisitInput R := by
  refine ⟨h.receivers, h.separate, ?_⟩
  intro r hr
  obtain ⟨a,hs⟩ := h.projected r hr
  filter_upwards [hs _ (sub_pos.mpr a.bound)] with N hN
  obtain ⟨S,w,hw,hpoint⟩ := hN
  exact ⟨S,w,by linarith only [hw],hpoint⟩

/-- This asks for actual finite prefix families and suffixes for an
arbitrary truncation. No source count or density conclusion is assumed. -/
def Delivery (Y : Finset ℕ) (B : ℕ → Finset ℕ) (r : ℝ) (k : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (bid : ℕ → ℕ) (R : Finset ℕ),
    (∀ y ∈ Y, bid y ≤ n) ∧
    (∀ j < n, ∀ y ∈ Y, j+1 ≤ bid y → y % modulus ∈ B (j+1)) ∧
    Assembly Y bid (discount r k n) R ∧ Forecast R

theorem sharp_from_last_stage {Y : Finset ℕ} {B : ℕ → Finset ℕ} {r : ℝ} {k : ℕ}
    (source : Ridge Y) (stage : LastStage B r k) (supply : Delivery Y B r k) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨n,hn,hu⟩ := stage.finite source
  obtain ⟨bid,R,hb,hc,ha,hv⟩ := supply n hn
  obtain ⟨a⟩ := hu bid hb hc
  exact sharp_from_bids a ha hv.visits_input

theorem from_last_stage {Y : Finset ℕ} {B : ℕ → Finset ℕ} {r : ℝ} {k : ℕ}
    (source : Ridge Y) (stage : LastStage B r k) (supply : Delivery Y B r k) :
    ∃ δ : ℝ, 1.54281805 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hr⟩ := sharp_from_last_stage source stage supply
  exact ⟨δ, lt_trans (div_lt_div_of_pos_right
    (show (1.54281805:ℝ) < 1.54281805130709276 by norm_num) (by positivity : (0:ℝ) < 2^36840)) hl, hr⟩

#print axioms Forecast.visits_input
#print axioms from_last_stage

end CollatzDeltaOne.PrimeTransfer.Prices
end
