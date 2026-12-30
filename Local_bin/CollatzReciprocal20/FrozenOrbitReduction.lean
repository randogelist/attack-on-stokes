import CollatzDensity
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace ConditionalClosure
open CollatzAP

/-- The original, fixed 22 residue classes modulo 384. -/
def residues : Finset ℕ :=
  {27, 31, 39, 63, 91, 103, 111, 123, 127, 159, 175,
   199, 219, 231, 255, 283, 295, 303, 319, 327, 367, 379}

def FrozenC (n : ℕ) : Prop := 0 < n ∧ n % 384 ∈ residues

theorem residue_count : residues.card = 22 := by decide +kernel

theorem one_not_frozen : ¬ FrozenC 1 := by
  unfold FrozenC residues
  decide +kernel

theorem frozen_gt_one {n : ℕ} (hn : FrozenC n) : 1 < n := by
  have hp := hn.1
  have hne : n ≠ 1 := fun h => one_not_frozen (h ▸ hn)
  omega

/-- The exact orbit-meeting specification, now supplied by a closed proof. -/
def FrozenOrbitReduction : Prop :=
  ∀ n : ℕ, 0 < n → ∃ c : ℕ,
    0 < c ∧ c ≤ n ∧ (c = 1 ∨ FrozenC c) ∧ Meets n c

theorem family_16_3 (t : Nat) : Meets (16 * t + 3) (9 * t + 2) := by
  have l0 : H (16 * t + 3) = 24 * t + 5 := by
    unfold H
    split <;> omega
  have l1 : H (24 * t + 5) = 36 * t + 8 := by
    unfold H
    split <;> omega
  have l2 : H (36 * t + 8) = 18 * t + 4 := by
    unfold H
    split <;> omega
  have l3 : H (18 * t + 4) = 9 * t + 2 := by
    unfold H
    split <;> omega
  exact ⟨4, 0, by simp only [orbit, l0, l1, l2, l3]⟩

theorem family_32_11 (t : Nat) : Meets (32 * t + 11) (27 * t + 10) := by
  have l0 : H (32 * t + 11) = 48 * t + 17 := by
    unfold H
    split <;> omega
  have l1 : H (48 * t + 17) = 72 * t + 26 := by
    unfold H
    split <;> omega
  have l2 : H (72 * t + 26) = 36 * t + 13 := by
    unfold H
    split <;> omega
  have l3 : H (36 * t + 13) = 54 * t + 20 := by
    unfold H
    split <;> omega
  have l4 : H (54 * t + 20) = 27 * t + 10 := by
    unfold H
    split <;> omega
  exact ⟨5, 0, by simp only [orbit, l0, l1, l2, l3, l4]⟩

theorem family_32_23 (t : Nat) : Meets (32 * t + 23) (27 * t + 20) := by
  have l0 : H (32 * t + 23) = 48 * t + 35 := by
    unfold H
    split <;> omega
  have l1 : H (48 * t + 35) = 72 * t + 53 := by
    unfold H
    split <;> omega
  have l2 : H (72 * t + 53) = 108 * t + 80 := by
    unfold H
    split <;> omega
  have l3 : H (108 * t + 80) = 54 * t + 40 := by
    unfold H
    split <;> omega
  have l4 : H (54 * t + 40) = 27 * t + 20 := by
    unfold H
    split <;> omega
  exact ⟨5, 0, by simp only [orbit, l0, l1, l2, l3, l4]⟩

theorem family_128_7 (t : Nat) : Meets (128 * t + 7) (54 * t + 3) := by
  have l0 : H (128 * t + 7) = 192 * t + 11 := by
    unfold H
    split <;> omega
  have l1 : H (192 * t + 11) = 288 * t + 17 := by
    unfold H
    split <;> omega
  have l2 : H (288 * t + 17) = 432 * t + 26 := by
    unfold H
    split <;> omega
  have l3 : H (432 * t + 26) = 216 * t + 13 := by
    unfold H
    split <;> omega
  have l4 : H (216 * t + 13) = 324 * t + 20 := by
    unfold H
    split <;> omega
  have l5 : H (324 * t + 20) = 162 * t + 10 := by
    unfold H
    split <;> omega
  have l6 : H (162 * t + 10) = 81 * t + 5 := by
    unfold H
    split <;> omega
  have r0 : H (54 * t + 3) = 81 * t + 5 := by
    unfold H
    split <;> omega
  exact ⟨7, 1, by simp only [orbit, l0, l1, l2, l3, l4, l5, l6, r0]⟩

theorem family_128_43 (t : Nat) : Meets (128 * t + 43) (81 * t + 28) := by
  have l0 : H (128 * t + 43) = 192 * t + 65 := by
    unfold H
    split <;> omega
  have l1 : H (192 * t + 65) = 288 * t + 98 := by
    unfold H
    split <;> omega
  have l2 : H (288 * t + 98) = 144 * t + 49 := by
    unfold H
    split <;> omega
  have l3 : H (144 * t + 49) = 216 * t + 74 := by
    unfold H
    split <;> omega
  have l4 : H (216 * t + 74) = 108 * t + 37 := by
    unfold H
    split <;> omega
  have l5 : H (108 * t + 37) = 162 * t + 56 := by
    unfold H
    split <;> omega
  have l6 : H (162 * t + 56) = 81 * t + 28 := by
    unfold H
    split <;> omega
  exact ⟨7, 0, by simp only [orbit, l0, l1, l2, l3, l4, l5, l6]⟩

theorem family_64_15 (t : Nat) : Meets (64 * t + 15) (32 * t + 7) := by
  have l0 : H (64 * t + 15) = 96 * t + 23 := by
    unfold H
    split <;> omega
  have l1 : H (96 * t + 23) = 144 * t + 35 := by
    unfold H
    split <;> omega
  have l2 : H (144 * t + 35) = 216 * t + 53 := by
    unfold H
    split <;> omega
  have l3 : H (216 * t + 53) = 324 * t + 80 := by
    unfold H
    split <;> omega
  have l4 : H (324 * t + 80) = 162 * t + 40 := by
    unfold H
    split <;> omega
  have l5 : H (162 * t + 40) = 81 * t + 20 := by
    unfold H
    split <;> omega
  have r0 : H (32 * t + 7) = 48 * t + 11 := by
    unfold H
    split <;> omega
  have r1 : H (48 * t + 11) = 72 * t + 17 := by
    unfold H
    split <;> omega
  have r2 : H (72 * t + 17) = 108 * t + 26 := by
    unfold H
    split <;> omega
  have r3 : H (108 * t + 26) = 54 * t + 13 := by
    unfold H
    split <;> omega
  have r4 : H (54 * t + 13) = 81 * t + 20 := by
    unfold H
    split <;> omega
  exact ⟨6, 5, by simp only [orbit, l0, l1, l2, l3, l4, l5, r0, r1, r2, r3, r4]⟩

theorem family_128_59 (t : Nat) : Meets (128 * t + 59) (54 * t + 25) := by
  have l0 : H (128 * t + 59) = 192 * t + 89 := by
    unfold H
    split <;> omega
  have l1 : H (192 * t + 89) = 288 * t + 134 := by
    unfold H
    split <;> omega
  have l2 : H (288 * t + 134) = 144 * t + 67 := by
    unfold H
    split <;> omega
  have l3 : H (144 * t + 67) = 216 * t + 101 := by
    unfold H
    split <;> omega
  have l4 : H (216 * t + 101) = 324 * t + 152 := by
    unfold H
    split <;> omega
  have l5 : H (324 * t + 152) = 162 * t + 76 := by
    unfold H
    split <;> omega
  have l6 : H (162 * t + 76) = 81 * t + 38 := by
    unfold H
    split <;> omega
  have r0 : H (54 * t + 25) = 81 * t + 38 := by
    unfold H
    split <;> omega
  exact ⟨7, 1, by simp only [orbit, l0, l1, l2, l3, l4, l5, l6, r0]⟩

theorem family_128_95 (t : Nat) : Meets (128 * t + 95) (64 * t + 47) := by
  have l0 : H (128 * t + 95) = 192 * t + 143 := by
    unfold H
    split <;> omega
  have l1 : H (192 * t + 143) = 288 * t + 215 := by
    unfold H
    split <;> omega
  have l2 : H (288 * t + 215) = 432 * t + 323 := by
    unfold H
    split <;> omega
  have l3 : H (432 * t + 323) = 648 * t + 485 := by
    unfold H
    split <;> omega
  have l4 : H (648 * t + 485) = 972 * t + 728 := by
    unfold H
    split <;> omega
  have l5 : H (972 * t + 728) = 486 * t + 364 := by
    unfold H
    split <;> omega
  have l6 : H (486 * t + 364) = 243 * t + 182 := by
    unfold H
    split <;> omega
  have r0 : H (64 * t + 47) = 96 * t + 71 := by
    unfold H
    split <;> omega
  have r1 : H (96 * t + 71) = 144 * t + 107 := by
    unfold H
    split <;> omega
  have r2 : H (144 * t + 107) = 216 * t + 161 := by
    unfold H
    split <;> omega
  have r3 : H (216 * t + 161) = 324 * t + 242 := by
    unfold H
    split <;> omega
  have r4 : H (324 * t + 242) = 162 * t + 121 := by
    unfold H
    split <;> omega
  have r5 : H (162 * t + 121) = 243 * t + 182 := by
    unfold H
    split <;> omega
  exact ⟨7, 6, by simp only [orbit, l0, l1, l2, l3, l4, l5, l6, r0, r1, r2, r3, r4, r5]⟩

/-- Exhaustive finite residue classification, checked by the kernel. -/
private theorem residue_table : ∀ r : Fin 384,
    (r.val ∈ residues ↔
      r.val % 4 = 3 ∧ r.val % 3 ≠ 2 ∧
      r.val % 16 ≠ 3 ∧ r.val % 32 ≠ 11 ∧ r.val % 32 ≠ 23 ∧
      r.val % 128 ≠ 7 ∧ r.val % 128 ≠ 43 ∧
      r.val % 64 ≠ 15 ∧ r.val % 128 ≠ 59 ∧ r.val % 128 ≠ 95) := by
  decide +kernel

/-- Every n > 1 outside C has a smaller positive meeting representative. -/
theorem descent_outside_frozen (n : ℕ) (hn : 1 < n) (hnc : ¬ FrozenC n) :
    ∃ m, 0 < m ∧ m < n ∧ Meets n m := by
  by_cases heven : n % 2 = 0
  · refine ⟨n / 2, by omega, by omega, 1, 0, ?_⟩
    simp [orbit, H, heven]
  have hodd : n % 2 = 1 := by omega
  by_cases h4 : n % 4 = 1
  · refine ⟨(3 * n + 1) / 4, by omega, by omega, 2, 0, ?_⟩
    have hfirst : H n = (3 * n + 1) / 2 := by simp [H, hodd]
    have he : ((3 * n + 1) / 2) % 2 = 0 := by omega
    simp only [orbit, hfirst]
    simp [H, he, Nat.div_div_eq_div_mul]
  by_cases h3 : n % 3 = 2
  · refine ⟨2 * (n / 3) + 1, by omega, by omega, 0, 1, ?_⟩
    simp only [orbit, h_double_add_one]
    omega
  by_cases h16 : n % 16 = 3
  · have he : n = 16 * (n / 16) + 3 := by omega
    refine ⟨9 * (n / 16) + 2, by omega, by omega, ?_⟩
    have hmeet := family_16_3 (n / 16)
    rw [← he] at hmeet
    exact hmeet
  by_cases h32a : n % 32 = 11
  · have he : n = 32 * (n / 32) + 11 := by omega
    refine ⟨27 * (n / 32) + 10, by omega, by omega, ?_⟩
    have hmeet := family_32_11 (n / 32)
    rw [← he] at hmeet
    exact hmeet
  by_cases h32b : n % 32 = 23
  · have he : n = 32 * (n / 32) + 23 := by omega
    refine ⟨27 * (n / 32) + 20, by omega, by omega, ?_⟩
    have hmeet := family_32_23 (n / 32)
    rw [← he] at hmeet
    exact hmeet
  by_cases h128a : n % 128 = 7
  · have he : n = 128 * (n / 128) + 7 := by omega
    refine ⟨54 * (n / 128) + 3, by omega, by omega, ?_⟩
    have hmeet := family_128_7 (n / 128)
    rw [← he] at hmeet
    exact hmeet
  by_cases h128b : n % 128 = 43
  · have he : n = 128 * (n / 128) + 43 := by omega
    refine ⟨81 * (n / 128) + 28, by omega, by omega, ?_⟩
    have hmeet := family_128_43 (n / 128)
    rw [← he] at hmeet
    exact hmeet
  by_cases h64 : n % 64 = 15
  · have he : n = 64 * (n / 64) + 15 := by omega
    refine ⟨32 * (n / 64) + 7, by omega, by omega, ?_⟩
    have hmeet := family_64_15 (n / 64)
    rw [← he] at hmeet
    exact hmeet
  by_cases h59 : n % 128 = 59
  · have he : n = 128 * (n / 128) + 59 := by omega
    refine ⟨54 * (n / 128) + 25, by omega, by omega, ?_⟩
    have hmeet := family_128_59 (n / 128)
    rw [← he] at hmeet
    exact hmeet
  by_cases h95 : n % 128 = 95
  · have he : n = 128 * (n / 128) + 95 := by omega
    refine ⟨64 * (n / 128) + 47, by omega, by omega, ?_⟩
    have hmeet := family_128_95 (n / 128)
    rw [← he] at hmeet
    exact hmeet
  exfalso
  apply hnc
  refine ⟨by omega, ?_⟩
  have hmod4 : (n % 384) % 4 = n % 4 := by omega
  have hmod3 : (n % 384) % 3 = n % 3 := by omega
  have hmod16 : (n % 384) % 16 = n % 16 := by omega
  have hmod32 : (n % 384) % 32 = n % 32 := by omega
  have hmod64 : (n % 384) % 64 = n % 64 := by omega
  have hmod128 : (n % 384) % 128 = n % 128 := by omega
  apply (residue_table ⟨n % 384, Nat.mod_lt _ (by decide)⟩).mpr
  change (n % 384) % 4 = 3 ∧ (n % 384) % 3 ≠ 2 ∧
    (n % 384) % 16 ≠ 3 ∧ (n % 384) % 32 ≠ 11 ∧ (n % 384) % 32 ≠ 23 ∧
    (n % 384) % 128 ≠ 7 ∧ (n % 384) % 128 ≠ 43 ∧
    (n % 384) % 64 ≠ 15 ∧ (n % 384) % 128 ≠ 59 ∧ (n % 384) % 128 ≠ 95
  rw [hmod4, hmod3, hmod16, hmod32, hmod64, hmod128]
  exact ⟨by omega, h3, h16, h32a, h32b, h128a, h128b, h64, h59, h95⟩

/-- Strong induction compiles strict class descent into the frozen representative. -/
theorem representative_meets (n : ℕ) (hn : 0 < n) :
    ∃ c, 0 < c ∧ c ≤ n ∧ (c = 1 ∨ FrozenC c) ∧ Meets n c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact ⟨n, hn, le_rfl, Or.inl h1, meets_refl n⟩
    by_cases hc : FrozenC n
    · exact ⟨n, hn, le_rfl, Or.inr hc, meets_refl n⟩
    obtain ⟨m, hm, hmn, hmeet⟩ := descent_outside_frozen n (by omega) hc
    obtain ⟨c, hc, hcm, hclass, hmc⟩ := ih m hmn hm
    exact ⟨c, hc, hcm.trans (Nat.le_of_lt hmn), hclass, meets_trans hmeet hmc⟩

theorem frozen_orbit_reduction : FrozenOrbitReduction := representative_meets

end ConditionalClosure
