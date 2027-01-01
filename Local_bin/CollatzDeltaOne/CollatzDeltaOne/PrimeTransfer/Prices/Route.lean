import CollatzDeltaOne.PrimeTransfer.Prices.Grid
import CollatzDeltaOne.PrimeTransfer.Prices.Offers

/-!
Select the first four bids and then apply the finite last-stage
argument. The source, integer table, lift construction, and actual
receiver families are hypotheses. No bid choice is an input.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

theorem fraction_last (E : Finset ℕ) : fraction 5 E = reject E := by
  change (2^762 * 3 / (2 * (3 : ℝ)^8972)) * (E.card : ℝ) = _
  unfold reject
  rw [div_mul_eq_mul_div, mul_assoc]

theorem Grid.covers (g : Grid) {i k : ℕ} (hi : i ≤ 4) (hp : 0 < g.limitAt i k) :
    (2:ℝ)^(24 + scaleBits i) / 3^(digits i) ≤ g.limitAt i k := by
  have hn : (10:ℕ)^24 * 2^(24 + scaleBits i) ≤ 3^(digits i) := by
    interval_cases i <;> decide +kernel
  exact row_enlargement (F := g.F i) (k := k) hn (row_pos.mp hp)

def Grid.finalStage (g : Grid) {k : ℕ} {B : ℕ → Finset ℕ}
    (hk : k ≤ openingSteps) (hp : 0 < g.limitAt 4 k) (h0 : X0 ≤ reject (B 0))
    (batch : Batch B (share 5) (g.allowance 4 k)) : LastStage B rate k where
  first := h0
  nested := batch.nested
  ratio := rfl
  hG := coeff 4
  pos := (coefficients 4 le_rfl).2.1
  V := realRow (g.V 4)
  f := g.limitAt 4
  zero := row_zero (V := g.V 4) (a := 0) (g.zero 4 le_rfl)
  one := row_zero (V := g.V 4) (a := 1) g.one
  step := fun j hj hu => row_terminal_le (V := g.V 4) (a := j) (b := 6224790086443310388891794)
    (by norm_num [X0, gridUnit]) (g.last j hj (hu.trans_le hk))
  slack := g.strict le_rfl hk hp
  paid := by
    intro n
    simp only [← fraction_last]
    exact batch.paid (share_pos _).le n

/-- The predicate ready records the availability of the old prefix
families outside E at a particular stage and remaining budget. The
extension and delivery laws are the geometric inputs. -/
structure Route (g : Grid) (Y : Finset ℕ) where
  ready : ℕ → ℕ → Finset ℕ → Prop
  opening : ∃ E, ready 0 openingSteps E ∧ fraction 0 E ^ 65536 * (2:ℝ)^14425 ≤ 1
  extend : ∀ i < 4, ∀ k ≤ openingSteps, ∀ E, ready i k E →
    fraction i E ≤ g.limitAt i k →
    (2:ℝ)^(24 + scaleBits i) / 3^(digits i) ≤ g.limitAt i k →
    ∃ B, Batch B (share (i+1)) (g.allowance i k) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → ready (i+1) (k-j) (B j)
  finish : ∀ k ≤ openingSteps, ∀ E, ready 4 k E →
    fraction 4 E ≤ g.limitAt 4 k →
    (2:ℝ)^(24 + scaleBits 4) / 3^(digits 4) ≤ g.limitAt 4 k →
    ∃ B, X0 ≤ reject (B 0) ∧ Batch B (share 5) (g.allowance 4 k) ∧ Offers Y B k

namespace Route

variable {g : Grid} {Y : Finset ℕ} (a : Route g Y)

theorem reach (i : ℕ) (hi : i ≤ 4) :
    ∃ k ≤ openingSteps, ∃ E, a.ready i k E ∧ fraction i E < g.limitAt i k := by
  induction i with
  | zero =>
    obtain ⟨E,hr,h⟩ := a.opening
    exact ⟨openingSteps, le_rfl, E, hr, g.start h⟩
  | succ i ih =>
    obtain ⟨k,hk,E,hr,h⟩ := ih (by omega)
    have hp := (fraction_nonneg i E).trans_lt h
    obtain ⟨B,hb,hn⟩ := a.extend i hi k hk E hr h.le (g.covers (by omega) hp)
    obtain ⟨j,hj,hjk,hf⟩ := g.choose hi hk hp hb
    exact ⟨k-j, (Nat.sub_le _ _).trans hk, B j, hn j hj hjk, hf⟩

include a in
theorem natural_density (source : Ridge Y) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨k,hk,E,hr,h⟩ := a.reach 4 le_rfl
  have hp := (fraction_nonneg 4 E).trans_lt h
  obtain ⟨B,h0,hb,hs⟩ := a.finish k hk E hr h.le (g.covers le_rfl hp)
  let last := g.finalStage hk hp h0 hb
  have ht := terminal_steps last.zero last.one last.slack
  exact sharp_from_last_stage source last (hs.delivery hk (by omega))

#print axioms reach
#print axioms natural_density

end Route
end CollatzDeltaOne.PrimeTransfer.Prices
end
