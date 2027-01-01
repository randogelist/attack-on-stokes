import CollatzMonks.CriticalResidue.R14.Spine.Cutoffs

namespace CollatzMonks.CriticalResidue.R14
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-! A triangular array of explicit preimages. Each new doubling adds
the powers of two in the residue class 2 mod 3. -/

private def idx : ℕ → ℕ
  | 0 => 0
  | t+1 => 4 * idx t + 2

private theorem idx_lt (t : ℕ) : idx t < 4^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [idx, pow_succ]
    omega

private theorem idx_mono : StrictMono idx := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [show idx (t+1) = 4 * idx t + 2 by rfl]
  omega

private theorem idx_hit (t : ℕ) : hitBy (2*t+1) (3*idx t+2) := by
  induction t with
  | zero => exact ⟨1, le_rfl, rfl⟩
  | succ t ih =>
    have e : 3*idx (t+1)+2 = 2*(2*(3*idx t+2)) := by rw [idx]; ring
    rw [e, show 2*(t+1)+1 = (2*t+1+1)+1 by omega, even_timed, even_timed]
    exact ih

theorem lane_power (t : ℕ) : t+1 ≤ apHits (2*t+1) (4^t) := by
  have sub : (range (t+1)).image idx ⊆
      (range (4^t)).filter (fun i => hitBy (2*t+1) (3*i+2)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have h : i ≤ t := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr ((idx_mono.monotone h).trans_lt (idx_lt t)),
      hitBy_mono (by omega) (idx_hit i)⟩
  have hh := card_le_card sub
  rw [card_image_of_injective _ idx_mono.injective, card_range] at hh
  exact hh

theorem apHits_mono {T U m n : ℕ} (ht : T ≤ U) (hn : m ≤ n) :
    apHits T m ≤ apHits U n := by
  unfold apHits
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le hn), hitBy_mono ht hh⟩

theorem timed_mono {T U m n : ℕ} (ht : T ≤ U) (hn : m ≤ n) :
    timedCount T m ≤ timedCount U n := by
  unfold timedCount
  apply card_le_card
  intro i hi
  obtain ⟨hl, hh⟩ := mem_filter.mp hi
  obtain ⟨h1, h2⟩ := mem_Icc.mp hl
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2.trans hn⟩, hitBy_mono ht hh⟩

theorem power_pair (t : ℕ) : t*(t+1)+1 ≤ timedCount (2*t+2) (4^t) := by
  induction t with
  | zero => exact timed_one_le _ (by decide)
  | succ t ih =>
    have h1 := lane_power t
    have h2 := h1.trans (apHits_mono (show 2*t+1 ≤ 2*t+2 by omega)
      (show 4^t ≤ 2*4^t by omega))
    have ea : (t+1)*(t+1+1)+1 = (t*(t+1)+1+(t+1))+(t+1) := by ring
    have eb : 4^(t+1) = 2*(2*4^t) := by rw [pow_succ]; ring
    have hs : timedCount (2*t+2+1) (2*4^t) =
        timedCount (2*t+2) (4^t) + apHits (2*t+1) (4^t) := by
      exact timed_split (2*t+1) (4^t) (by omega)
    rw [ea, eb, show 2*(t+1)+2 = 2*t+2+2 by omega,
      timed_split (2*t+2) (2*4^t) (by omega), hs]
    exact Nat.add_le_add (Nat.add_le_add ih h1) h2

theorem power_odd (t : ℕ) : (t+1)^2+1 ≤ timedCount (2*t+3) (2*4^t) := by
  have ea : (t+1)^2+1 = (t*(t+1)+1)+(t+1) := by ring
  rw [ea, show 2*t+3 = (2*t+1)+2 by omega, timed_split (2*t+1) (4^t) (by omega)]
  exact Nat.add_le_add (power_pair t) (lane_power t)

theorem sample_explicit {K j t T : ℕ}
    (h : 3*(2*4^t) ≤ K*j) (hj : j ≤ (t+1)^2) (ht : 2*t+3 ≤ T) :
    j+1 ≤ timedCount T (K*j/3) := by
  have hn : 2*4^t ≤ K*j/3 := by omega
  exact (Nat.add_le_add hj (le_refl 1)).trans ((power_odd t).trans (timed_mono ht hn))

theorem dyadic_hits : 362521601 ≤ timedCount 38081 (2^38079) := by
  have he : 2 * (4:ℕ)^19039 = 2^38079 := by decide +kernel
  have h := power_odd 19039
  rw [he] at h
  exact h

/-- The two endpoint comparisons suffice for every j in the indicated range. -/
theorem timed_prefix (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 362521600) :
    j+1 ≤ timedCount 38081 (2^38053*j/3) := by
  by_cases h : j ≤ 201326592
  · apply sample_explicit (t := 19025)
    · exact (show 3*(2*4^19025) ≤ (2:ℕ)^38053 * 1 by decide +kernel).trans
        (Nat.mul_le_mul_left _ hj)
    · exact h.trans (by decide)
    · decide
  · apply sample_explicit (t := 19039)
    · have hL : 201326592 ≤ j := by omega
      exact (show 3*(2*4^19039) ≤ (2:ℕ)^38053 * 201326592 by decide +kernel).trans
        (Nat.mul_le_mul_left _ hL)
    · exact hu.trans (by decide)
    · decide

def Tail : Prop :=
  ∀ j : ℕ, 362521600 < j → Sample (2^38053) j

theorem cutoffs_iff_tail : Cutoffs (2^38053) ↔ Tail := by
  rw [cutoffs_iff_samples (by decide +kernel : 3 ≤ (2:ℕ)^38053)]
  constructor
  · exact fun h j hj => h j (by omega)
  · intro h j hj
    rcases le_or_gt j 362521600 with hu | hu
    · exact ⟨38081, timed_prefix j hj hu⟩
    · exact h j hu

/-- Convert an initial segment of the sampled tests back to every integer cutoff.
The same time T works throughout. -/
theorem timed_range {K M T : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ M → j+1 ≤ timedCount T (K*j/3))
    {n : ℕ} (hn : 1 ≤ n) (hu : 3*(n+1) ≤ K*(M+1)) :
    3*(n+1) ≤ K*timedCount T n := by
  by_cases hm : timedCount T n ≤ M
  · by_contra hf
    have hle : K*timedCount T n/3 ≤ n := by omega
    have bad := (h _ (timed_one_le T hn) hm).trans (timed_mono le_rfl hle)
    omega
  · exact hu.trans (Nat.mul_le_mul_left K (by omega))

theorem finite_prefix {n : ℕ} (hn : 1 ≤ n) (hu : 3*(n+1) ≤ 2^38053*362521601) :
    3*(n+1) ≤ 2^38053*timedCount 38081 n :=
  timed_range (K := 2^38053) (M := 362521600) (T := 38081) timed_prefix hn hu

theorem dyadic_prefix {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 2^38079) :
    3*(n+1) ≤ 2^38053*timedCount 38081 n := by
  apply finite_prefix hn
  exact (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hu)).trans
    (by decide +kernel : 3*((2:ℕ)^38079+1) ≤ 2^38053*362521601)

end
end CollatzMonks.CriticalResidue.R14
