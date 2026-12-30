import FrontierArchive.Crown.Minimum
import FrontierArchive.Crown.WeightedCounting
import FrontierArchive.Crown.RootBudget
import FrontierArchive.Crown.SuperdyadicAnchor

open scoped BigOperators

noncomputable section

namespace CollatzHalfHeight

local instance badDecidable : DecidablePred Bad :=
  fun n => Classical.propDecidable (Bad n)

def badSet : Set ℕ := {n | Bad n}

def badSlice (L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico L (2 ^ L)).filter Bad

def rootCarrier (L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 (2 ^ L)).filter E

/-- Uniform root cardinality input, expressed in the actual dyadic shells.
No root-growth estimate is postulated as an axiom or proved by this definition. -/
def RootShellPowerBound (C q : ℝ) : Prop :=
  ∀ L k : ℕ, k < L → ((rootShell (rootCarrier L) k).card : ℝ) ≤
    C * (Real.sqrt 2 * q) ^ k

theorem badSlice_bad {L n : ℕ} (hn : n ∈ badSlice L) : Bad n := by
  classical
  exact (Finset.mem_filter.mp hn).2

theorem badSlice_range {L n : ℕ} (hn : n ∈ badSlice L) : n < 2 ^ L := by
  classical
  exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2

theorem rootCarrier_positive {L e : ℕ} (he : e ∈ rootCarrier L) : 0 < e := by
  classical
  have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).1
  omega

theorem rootCarrier_range {L e : ℕ} (he : e ∈ rootCarrier L) : e < 2 ^ L := by
  classical
  exact (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2

theorem minimum_lands_in_carrier {L n : ℕ} (hn : n ∈ badSlice L) :
    rho n ∈ rootCarrier L := by
  classical
  have hb := badSlice_bad hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, bad_minimum_root hb⟩
  · exact rho_pos hb.1
  · exact lt_of_le_of_lt (rho_le_self n) (badSlice_range hn)

def blockDenom (L : ℕ) : ℝ := (2 : ℝ) ^ L - (L : ℝ)

def badDensity (X : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((badSlice (X j)).card : ℝ) / blockDenom (X j)

def shallowDensity (X : ℕ → ℕ) (k j : ℕ) : ℝ :=
  ((oddShort (badSlice (X j)) hitTime k).card : ℝ) / blockDenom (X j)

def movingTail (X : ℕ → ℕ) (p j : ℕ) : ℝ :=
  ((oddLong (badSlice (X j)) hitTime (X j / p)).card : ℝ) / blockDenom (X j)

theorem blockDenom_pos {L : ℕ} (hL : 4 ≤ L) : 0 < blockDenom L := by
  have hp := Superdyadic.sq_le_two_pow hL
  have hlt : L < 2 ^ L := by nlinarith
  have hr : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hlt
  exact sub_pos.mpr hr

theorem shallowDensity_nonneg (X : ℕ → ℕ) (k j : ℕ) (hL : 4 ≤ X j) :
    0 ≤ shallowDensity X k j :=
  div_nonneg (Nat.cast_nonneg _) (blockDenom_pos hL).le

theorem shallowDensity_le_badDensity
    (X : ℕ → ℕ) (k j : ℕ) (hL : 4 ≤ X j) :
    shallowDensity X k j ≤ badDensity X j := by
  apply div_le_div_of_nonneg_right _ (blockDenom_pos hL).le
  exact_mod_cast Finset.card_le_card (Finset.filter_subset
    (fun n => oddCount n (hitTime n) ≤ k) (badSlice (X j)))

theorem shallowDensity_mono
    (X : ℕ → ℕ) (j : ℕ) (hL : 4 ≤ X j) :
    Monotone (fun k => shallowDensity X k j) := by
  intro k r hkr
  apply div_le_div_of_nonneg_right _ (blockDenom_pos hL).le
  have hsub : oddShort (badSlice (X j)) hitTime k ⊆
      oddShort (badSlice (X j)) hitTime r := by
    intro n hn
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hs, hk.trans hkr⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Finite blocks are exhausted at some finite odd-step cutoff. No uniform
bound on that cutoff is asserted. -/
theorem SHALLOW_DENSITY_FINITE_EXHAUSTION (X : ℕ → ℕ) (j : ℕ) :
    ∃ k, shallowDensity X k j = badDensity X j := by
  let s := badSlice (X j)
  let k := ∑ n ∈ s, oddCount n (hitTime n)
  have hk : ∀ n ∈ s, oddCount n (hitTime n) ≤ k := by
    intro n hn
    exact Finset.single_le_sum (f := fun x => oddCount x (hitTime x))
      (fun _ _ => Nat.zero_le _) hn
  have hEq : oddShort s hitTime k = s := by
    ext n
    simp only [oddShort, Finset.mem_filter]
    exact ⟨fun h => h.1, fun hn => ⟨hn, hk n hn⟩⟩
  refine ⟨k, ?_⟩
  change ((oddShort s hitTime k).card : ℝ) / blockDenom (X j) =
    (s.card : ℝ) / blockDenom (X j)
  rw [hEq]

theorem EXACT_CROWN_SHORT_LONG_DENSITY
    (X : ℕ → ℕ) (p j : ℕ) :
    badDensity X j - movingTail X p j = shallowDensity X (X j / p) j := by
  have hp : ((badSlice (X j)).card : ℝ) =
      ((oddShort (badSlice (X j)) hitTime (X j / p)).card : ℝ) +
      ((oddLong (badSlice (X j)) hitTime (X j / p)).card : ℝ) := by
    exact_mod_cast ODD_STEP_PARTITION (badSlice (X j)) hitTime (X j / p)
  unfold badDensity movingTail shallowDensity
  rw [hp]
  ring

theorem countMass_bad_eq_card (s : Finset ℕ) :
    Superdyadic.countMass badSet s = ((s.filter Bad).card : ℝ) := by
  classical
  have hcard : ((s.filter Bad).card : ℝ) = ∑ n ∈ s.filter Bad, (1 : ℝ) := by simp
  rw [hcard, Finset.sum_filter]
  unfold Superdyadic.countMass
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hb : Bad n <;> simp [badSet, hb]

theorem BAD_DENSITY_IS_SUPERDYADIC_COUNTING
    (X : ℕ → ℕ) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) (j : ℕ) :
    badDensity X j = Superdyadic.blockCountingDensity X badSet j := by
  classical
  have hL := Superdyadic.scale_four_le X hX0 hrec j
  have hpow := Superdyadic.sq_le_two_pow hL
  have hle : X j ≤ 2 ^ X j := by nlinarith
  simp only [Superdyadic.blockCountingDensity, Superdyadic.countingDensity,
    countMass_bad_eq_card, Superdyadic.Block, hrec j, Nat.card_Ico]
  simp only [badDensity, blockDenom, badSlice,
    Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]

end CollatzHalfHeight
