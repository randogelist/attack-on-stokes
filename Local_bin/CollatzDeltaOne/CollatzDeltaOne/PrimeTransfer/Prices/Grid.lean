import CollatzDeltaOne.PrimeTransfer.Prices.Opening
import CollatzDeltaOne.PrimeTransfer.Prices.Rounding
import CollatzDeltaOne.PrimeTransfer.Prices.Quotes
import CollatzDeltaOne.PrimeTransfer.Prices.Batch

/-!
The five allowances, in units of 10^(-24). Only the lower side of
the integer grid calculation is needed. A table may round farther
down at any step if the opening comparison still holds.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def digits : ℕ → ℕ
  | 0 => 2091
  | 1 => 2808
  | 2 => 3762
  | 3 => 5030
  | 4 => 6719
  | _ => 8972

def scaleBits : ℕ → ℕ
  | 0 => 24
  | 1 => 48
  | 2 => 96
  | 3 => 192
  | 4 => 384
  | _ => 762

def share (i : ℕ) : ℝ := 2^(scaleBits i) * 3 / (2 * 3^(digits i))

def fraction (i : ℕ) (E : Finset ℕ) : ℝ := share i * (E.card : ℝ)

theorem share_pos (i : ℕ) : 0 < share i := by unfold share; positivity
theorem fraction_nonneg (i : ℕ) (E : Finset ℕ) : 0 ≤ fraction i E :=
  mul_nonneg (share_pos _).le (Nat.cast_nonneg _)

def slots : ℕ → ℝ
  | 0 => 4455
  | 1 => 5967
  | 2 => 7977
  | 3 => 10654
  | _ => 14225

def credit : ℕ → ℝ
  | 0 => 0.433790637
  | 1 => 0.408712332
  | 2 => 0.362136788
  | 3 => 0.341699626
  | _ => 0.368370730

def coeff (i : ℕ) : ℝ :=
  2^(2*scaleBits i - scaleBits (i+1)) * (1 - slots i / 49999999) * credit i / 0.525333

def num : ℕ → ℕ
  | 0 => 1032742803758168000000000000000000000
  | 1 => 973008447847744000000000000000000000
  | 2 => 18103950272705336000000000000000000000
  | 3 => 813397166213570000000000000000000000
  | _ => 168350135387383040000000000000000000000

def den : ℕ → ℕ
  | 2 => 26266649474667
  | 4 => 3752378496381
  | _ => 1250792832127

theorem coefficients (i : ℕ) (hi : i ≤ 4) :
    0 < den i ∧ 0 < coeff i ∧ (num i : ℝ) / den i = 10^24 * coeff i := by
  interval_cases i <;> norm_num [num, den, coeff, credit, slots, scaleBits]

def openingSteps : ℕ := 1073925

structure Grid where
  V : ℕ → ℕ → ℕ
  F : ℕ → ℕ → ℕ
  zero : ∀ i ≤ 4, V i 0 = 0
  one : V 4 1 = 0
  middle : ∀ i < 4, ∀ j < openingSteps,
    V i (j+1) ≤ (262144*V i j + F (i+1) j)/(262144+1)
  last : ∀ j : ℕ, 1 ≤ j → j < openingSteps →
    V 4 (j+1) ≤ (262144*V 4 j + 6224790086443310388891794)/(262144+1)
  rounded : ∀ i ≤ 4, ∀ k ≤ openingSteps, F i k ≤ roundedBid (num i) (den i) (V i k)
  crossing : 858501148000000000000000 ≤ F 0 openingSteps

namespace Grid

variable (g : Grid)

def limitAt (i : ℕ) : ℕ → ℝ := realRow (g.F i)
def allowance (i k : ℕ) : ℝ := (g.limitAt i k)^2 / coeff i

theorem start {E : Finset ℕ}
    (h : fraction 0 E ^ 65536 * (2:ℝ)^14425 ≤ 1) :
    fraction 0 E < g.limitAt 0 openingSteps := by
  refine (opening_crossing (fraction_nonneg 0 E) h).trans_le ?_
  apply row_start (F := g.F 0) (k := openingSteps)
  have hc : (858501148000000000000000:ℝ) ≤ g.F 0 openingSteps := by exact_mod_cast g.crossing
  exact le_trans (by norm_num) hc

theorem strict {i k : ℕ} (hi : i ≤ 4) (hk : k ≤ openingSteps)
    (hp : 0 < g.limitAt i k) :
    (g.limitAt i k)^2 < coeff i * realRow (g.V i) k := by
  obtain ⟨hl,_,hc⟩ := coefficients i hi
  exact row_sqrt (F := g.F i) (V := g.V i) (k := k) hl hc.le (g.rounded i hi k hk) (row_pos.mp hp)

theorem choose {i k : ℕ} {B : ℕ → Finset ℕ}
    (hi : i < 4) (hk : k ≤ openingSteps) (hp : 0 < g.limitAt i k)
    (batch : Batch B (share (i+1)) (g.allowance i k)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ fraction (i+1) (B j) < g.limitAt (i+1) (k-j) := by
  refine grid_bid (N := 262144) (r := rate) (p := fun j => fraction (i+1) (B j))
    (V := realRow (g.V i)) (F := g.limitAt (i+1)) (f := g.limitAt i)
    (by norm_num) rfl (coefficients i hi.le).2.1 (row_zero (V := g.V i) (a := 0) (g.zero i hi.le))
    ?_ (g.strict hi.le hk hp) (batch.paid (share_pos _).le k)
  intro j hj
  exact row_step (V := g.V i) (F := g.F (i+1)) (a := j) (g.middle i hi j (hj.trans_le hk))

end Grid

#print axioms Grid.start
#print axioms Grid.choose

end CollatzDeltaOne.PrimeTransfer.Prices
end
