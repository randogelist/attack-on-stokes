import FRONTIER_PRIME.Spine.Chains

/-!
# A finite cover by first-step rows

The short-chain bound controls the multiplier of the first successor.
The row retains the exact divisibility test. Dropping the requirement
that this divisor is the least one only enlarges the cover.
-/

noncomputable section

namespace FrontierPrime

open PrimeSeedAdmissibility
open scoped BigOperators

def exceptional (r : ℕ) : Prop :=
  IsPrimeRoot r ∧ ∃ h : ℕ, 1 ≤ h ∧
    (primeChain r h : ℝ) ≤ (r : ℝ) * Real.sqrt (Real.log r) ∧
    Nat.Prime (mersenne (primeChain r h))

def topM (X : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.log (2 * (X : ℝ)))⌋₊

def splitRow (X m : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter fun r =>
    Nat.Prime r ∧ Nat.Prime (m * r + 1) ∧ m * r + 1 ∣ mersenne r

theorem mem_splitRow {X m r : ℕ} :
    r ∈ splitRow X m ↔
      (X < r ∧ r ≤ 2 * X) ∧ Nat.Prime r ∧ Nat.Prime (m * r + 1) ∧
        m * r + 1 ∣ mersenne r := by
  simp only [splitRow, Finset.mem_filter, Finset.mem_Ioc]

theorem pow_modEq_one_iff {q r : ℕ} :
    2 ^ r ≡ 1 [MOD q] ↔ q ∣ mersenne r := by
  have h : (1 : ℕ) ≤ 2 ^ r := one_le_pow₀ (by decide)
  constructor
  · intro hp
    exact (Nat.modEq_iff_dvd' h).mp hp.symm
  · intro hd
    have hp : 1 ≡ 2 ^ r [MOD q] := (Nat.modEq_iff_dvd' h).mpr hd
    exact hp.symm

theorem splitRow_prime_pow {X m r : ℕ} (hr : r ∈ splitRow X m) :
    Nat.Prime (m * r + 1) ∧ 2 ^ r ≡ 1 [MOD (m * r + 1)] := by
  obtain ⟨_, _, hq, hd⟩ := mem_splitRow.mp hr
  exact ⟨hq, pow_modEq_one_iff.mpr hd⟩

/-- Every exceptional root in the window contributes to at least one row.
The witnessing multiplier comes from the first step, even for depth above one. -/
theorem exceptional_mem_splitRow {X r : ℕ} (hw : r ∈ Finset.Ioc X (2 * X))
    (he : exceptional r) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ topM X ∧ 2 ∣ m ∧ r ∈ splitRow X m := by
  obtain ⟨hr, h, hh, hshort, _⟩ := he
  obtain ⟨m, hm, heven, hstep⟩ := step_form hr.1 hr.2.1
  have hmul : m * r ≤ primeChain r h := by
    have hs := step_le_chain hr.1 hr.2.1 hh
    rw [hstep] at hs
    exact (Nat.le_succ _).trans hs
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr.1.pos
  have hright : (r : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast (Finset.mem_Ioc.mp hw).2
  have hbound : (r : ℝ) * (m : ℝ) ≤
      (r : ℝ) * Real.sqrt (Real.log (2 * (X : ℝ))) := by
    calc
      (r : ℝ) * (m : ℝ) = (m : ℝ) * (r : ℝ) := mul_comm _ _
      _ ≤ (primeChain r h : ℝ) := by exact_mod_cast hmul
      _ ≤ (r : ℝ) * Real.sqrt (Real.log r) := hshort
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Real.log_le_log hrpos hright)) hrpos.le
  have hmX : m ≤ topM X := by
    unfold topM
    apply Nat.le_floor
    by_contra hn
    exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hrpos)
  refine ⟨m, hm, hmX, heven, mem_splitRow.mpr ?_⟩
  rw [← hstep]
  exact ⟨Finset.mem_Ioc.mp hw, hr.1, primeStep_prime hr.1, primeStep_dvd r⟩

open scoped Classical in
theorem exceptional_card_le (X : ℕ) :
    ((Finset.Ioc X (2 * X)).filter exceptional).card ≤
      ∑ m ∈ (Finset.Icc 2 (topM X)).filter (fun m => 2 ∣ m), (splitRow X m).card := by
  classical
  let indices := (Finset.Icc 2 (topM X)).filter (fun m => 2 ∣ m)
  have hcover : (Finset.Ioc X (2 * X)).filter exceptional ⊆
      indices.biUnion (splitRow X) := by
    intro r hr
    obtain ⟨hw, he⟩ := Finset.mem_filter.mp hr
    obtain ⟨m, hm, hmX, heven, hrow⟩ := exceptional_mem_splitRow hw he
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmX⟩, heven⟩, hrow⟩
  exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le

end FrontierPrime

end
