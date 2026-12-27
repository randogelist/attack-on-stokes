import HLChan.PrimeRoot.Spine.Step
import HLChan.PrimeRoot.Spine.Center

/-! Exact partition on the support of the rational rough sum. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open MasterPackage.HardyLittlewood.ChanEndpoints
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

/-- The root predicate on an odd prime needs only a bounded search. -/
theorem root_iff_bounded {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    IsRoot q ↔ ∀ p ∈ Finset.Ico 3 q, p.Prime → step p ≠ q := by
  constructor
  · intro h p hp hpr he
    exact h.2.2 ⟨p, hpr, (Finset.mem_Ico.mp hp).1, he⟩
  · intro h
    refine ⟨hq, hq3, ?_⟩
    rintro ⟨p, hp, hp3, he⟩
    have hd := (order_dvd hp hq (he ▸ step_dvd p)).2
    have hl : p ≤ q - 1 := Nat.le_of_dvd (by omega) hd
    exact h p (Finset.mem_Ico.mpr ⟨hp3, by omega⟩) hp he

def Large (t q : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 2 * t < p ∧ step p = q ∧
    1 ≤ m ∧ 2 * m < t ∧ q = 2 * m * p + 1

def allRoots (s : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ s, IsRoot (n + 1 + i)

def allowed (t : ℕ) (s : Finset ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ s, IsRoot (n + 1 + i) ∨ Large t (n + 1 + i)

/-- A tuple is counted once, independently of the number of large successors. -/
def successorStart (t : ℕ) (s : Finset ℕ) (n : ℕ) : Prop :=
  allowed t s n ∧ ¬ allRoots s n

def rootSum (k t : ℕ) (s : Finset ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 (t ^ 2), if allRoots s n then roughQ k (t ^ 2) s n else 0

def correction (k t : ℕ) (s : Finset ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 (t ^ 2), if successorStart t s n then roughQ k (t ^ 2) s n else 0

/-- This quantity is signed. The centering is the original rational Euler product. -/
def deficit (k t : ℕ) (s : Finset ℕ) : ℚ :=
  ((t ^ 2 : ℕ) : ℚ) * ratLocalMain s (t ^ 2) - rootSum k t s

variable {k t n : ℕ} {s : Finset ℕ}

theorem roughQ_entry (ht : 2 ≤ t) (hs : s ⊆ Finset.range (t ^ 2))
    (hn : n ∈ Finset.Icc 1 (t ^ 2)) (hw : roughQ k (t ^ 2) s n ≠ 0)
    {i : ℕ} (hi : i ∈ s) :
    (n + 1 + i).Prime ∧ 3 ≤ n + 1 + i ∧ n + 1 + i ≤ 2 * t ^ 2 := by
  have hr : cut (t ^ 2) < (tupleProduct s n).minFac := by
    by_contra h
    exact hw (by rw [roughQ, if_neg h, mul_zero])
  have hc : cut (t ^ 2) < n := by
    by_contra h
    exact hw (by rw [roughQ, ratWeight, if_neg h, zero_mul])
  have hz : 1 ≤ cut (t ^ 2) := by
    unfold cut
    exact Nat.le_sqrt.mpr (by nlinarith)
  have hix := Finset.mem_range.mp (hs hi)
  have hnx := (Finset.mem_Icc.mp hn).2
  refine ⟨?_, by omega, by omega⟩
  by_contra hnp
  have hp := Nat.minFac_prime (show n + 1 + i ≠ 1 by omega)
  have hd : n + 1 + i ∣ tupleProduct s n :=
    Finset.dvd_prod_of_mem (fun j => n + 1 + j) hi
  have hle : (n + 1 + i).minFac ≤ cut (t ^ 2) :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hnp).trans (by omega))
  exact (not_le.mpr hr) ((Nat.minFac_le_of_dvd hp.two_le
    (dvd_trans (Nat.minFac_dvd _) hd)).trans hle)

theorem allowed_iff (ht : 2 ≤ t) (hs : s ⊆ Finset.range (t ^ 2))
    (hn : n ∈ Finset.Icc 1 (t ^ 2)) (hw : roughQ k (t ^ 2) s n ≠ 0) :
    allowed t s n ↔ ¬ touched (excluded t) s n := by
  constructor
  · rintro ha ⟨i, hi, hmem⟩
    obtain ⟨hp, h3, hb⟩ := roughQ_entry ht hs hn hw hi
    rcases ha i hi with hr | hl
    · exact root_not_excluded hr t hmem
    · exact ((selected_iff ht hp h3 hb).mpr hl).1 hmem
  · intro h i hi
    by_cases hr : IsRoot (n + 1 + i)
    · exact Or.inl hr
    obtain ⟨hp, h3, hb⟩ := roughQ_entry ht hs hn hw hi
    exact Or.inr ((selected_iff ht hp h3 hb).mp ⟨fun hm => h ⟨i, hi, hm⟩, hr⟩)

theorem split_start (k : ℕ) (ht : 2 ≤ t) (hs : s ⊆ Finset.range (t ^ 2))
    (hn : n ∈ Finset.Icc 1 (t ^ 2)) :
    (if touched (excluded t) s n then 0 else roughQ k (t ^ 2) s n) =
      (if allRoots s n then roughQ k (t ^ 2) s n else 0) +
      (if successorStart t s n then roughQ k (t ^ 2) s n else 0) := by
  by_cases hw : roughQ k (t ^ 2) s n = 0
  · simp [hw]
  have hi := allowed_iff ht hs hn hw
  by_cases hr : allRoots s n
  · have hfree := hi.mp (fun i h => Or.inl (hr i h))
    simp [hfree, hr, successorStart]
  · by_cases h : touched (excluded t) s n <;> simp [h, hr, successorStart, hi]

theorem clean_identity (k : ℕ) (ht : 2 ≤ t) (hs : s ⊆ Finset.range (t ^ 2)) :
    cleanQ k (t ^ 2) (excluded t) s = correction k t s - deficit k t s := by
  have he : (∑ n ∈ Finset.Icc 1 (t ^ 2),
      if touched (excluded t) s n then 0 else roughQ k (t ^ 2) s n) =
      rootSum k t s + correction k t s := by
    rw [rootSum, correction, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hn => split_start k ht hs hn
  rw [cleanQ, he, deficit]
  ring

end MasterPackage.HardyLittlewood.PrimeRoot
