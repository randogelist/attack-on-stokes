import CollatzDeltaOne.Prefix

/-! Ordinary Collatz counts. The right endpoint is included. -/
namespace CollatzDeltaOne.FrozenReduction
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 100000

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def reachesOne (n : ℕ) : Prop := ∃ k : ℕ, step^[k] n = 1

def count (N : ℕ) : ℕ := ((Icc 1 N).filter reachesOne).card

def HasDensity (δ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ)

def timedOdds (N T : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun x => Odd x ∧ ∃ j ≤ T, step^[j] x = 1)

def WitnessAt (v : ℕ) : Prop :=
  2^v ≤ 2^52859 * (timedOdds (2^v) (8*v)).card

/-- This cutoff must remain symbolic. -/
def FIN : Prop := WitnessAt (2^1061)

def decimalFloor : ℝ :=
  (5105969167145296222076024 : ℝ) / 10^15937

def Frozen : Prop :=
  ∃ δ : ℝ, HasDensity δ ∧ (1 : ℝ) / 2^52860 < decimalFloor ∧
    decimalFloor < δ ∧ δ ≤ 1

def odds (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ reachesOne x)

def band (n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => n < 3*x ∧ Odd x ∧ reachesOne x)

def IntervalBound (K : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ K * (band n).card

theorem timed_subset (N T : ℕ) : timedOdds N T ⊆ odds N := by
  intro x hx
  obtain ⟨h,ho,t,_,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h,ho,t,he⟩

theorem count_mono {n m : ℕ} (h : n ≤ m) : count n ≤ count m := by
  unfold count
  apply card_le_card
  intro x hx
  obtain ⟨hi, ha⟩ := mem_filter.mp hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans h⟩, ha⟩

end
end CollatzDeltaOne.FrozenReduction
