import MasterPackage.HardyLittlewood.RoughFourth.Spine.CollisionCount
import MasterPackage.HardyLittlewood.RoughFourth.Spine.LogTail

/-!
# Removing nonsquarefree rough entries

The finite estimate sums over all integers beyond the roughness cutoff.
The quotient by a prime square determines the shifted entry, even when
the shift is nonzero. No estimate for the distribution of primes is used.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

def repeated (j X k : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun n => Rough j X (n + k) ∧ ¬ Squarefree (n + k))

private def squareIndices (j X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (3 * X)).filter (fun p => X < p ^ j)

private def squareMultiples (X k p : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun n => p ^ 2 ∣ n + k)

private theorem square_witness {m : ℕ} (hm : 0 < m) (hs : ¬ Squarefree m) :
    ∃ p ∈ m.primeFactors, p ^ 2 ∣ m := by
  by_contra hnone
  apply hs
  intro d hd
  by_contra hu
  have hd1 : d ≠ 1 := by
    intro heq
    apply hu
    rw [heq]
    exact isUnit_one
  have hp := Nat.minFac_prime hd1
  have hpd := Nat.minFac_dvd d
  have hdd : d * d ∣ m := by simpa only [pow_two] using hd
  have hsq : d.minFac * d.minFac ∣ m := dvd_trans (mul_dvd_mul hpd hpd) hdd
  have hpm : d.minFac ∣ m := dvd_trans (dvd_mul_right _ _) hsq
  exact hnone ⟨d.minFac, hp.mem_primeFactors hpm hm.ne', by simpa only [pow_two] using hsq⟩

private theorem repeated_cover {j X k : ℕ} (hk : k ≤ X) :
    repeated j X k ⊆ (squareIndices j X).biUnion (squareMultiples X k) := by
  intro n hn
  obtain ⟨hi, hr, hs⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  have hm : 0 < n + k := by omega
  obtain ⟨p, hp, hd⟩ := square_witness hm hs
  have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
  have hpm := Nat.le_of_dvd hm (Nat.mem_primeFactors.mp hp).2.1
  have hpi : p ∈ squareIndices j X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, by omega⟩, hr p hp⟩
  exact Finset.mem_biUnion.mpr ⟨p, hpi, Finset.mem_filter.mpr ⟨hi, hd⟩⟩

private theorem squareMultiples_bound {X k p : ℕ} (hk : k ≤ X) (hp : 0 < p) :
    (squareMultiples X k p).card * p ^ 2 ≤ 3 * X :=
  shiftedMultiples_bound hk (pow_pos hp 2)

private theorem repeated_count {j X k : ℕ} (hk : k ≤ X) :
    ((repeated j X k).card : ℝ) ≤
      3 * (X : ℝ) * ∑ p ∈ squareIndices j X, 1 / (p : ℝ) ^ 2 := by
  have hc : (repeated j X k).card ≤
      ∑ p ∈ squareIndices j X, (squareMultiples X k p).card := by
    refine (Finset.card_le_card (repeated_cover (j := j) hk)).trans ?_
    apply Finset.card_biUnion_le
  have hc' : ((repeated j X k).card : ℝ) ≤
      ∑ p ∈ squareIndices j X, ((squareMultiples X k p).card : ℝ) := by
    exact_mod_cast hc
  rw [Finset.mul_sum]
  refine hc'.trans (Finset.sum_le_sum ?_)
  intro p hpi
  have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpi).1).1
  have hp : 0 < p := by omega
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (pow_pos hp' 2)).mpr
  exact_mod_cast squareMultiples_bound hk hp

/-- Peel off the minimum. The inequality 1/p² + 2/(p+1) ≤ 2/p
telescopes even if the remaining set has gaps. -/
private theorem reciprocal_squares (N : ℕ) (s : Finset ℕ) (a : ℕ)
    (hN : s.card ≤ N) (ha : 0 < a) (hs : ∀ p ∈ s, a ≤ p) :
    (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  induction N generalizing s a with
  | zero =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hz, Finset.sum_empty]
    positivity
  | succ N ih =>
    by_cases hne : s.Nonempty
    · let p := s.min' hne
      have hp : p ∈ s := s.min'_mem hne
      have hap : a ≤ p := hs p hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
      have hcard : (s.erase p).card ≤ N := by
        rw [Finset.card_erase_of_mem hp]
        omega
      have hrest : ∀ q ∈ s.erase p, p + 1 ≤ q := by
        intro q hq
        obtain ⟨hne', hqs⟩ := Finset.mem_erase.mp hq
        have hle : p ≤ q := s.min'_le q hqs
        omega
      have htail := ih (s.erase p) (p + 1) hcard (by omega) hrest
      have hstep : 1 / (p : ℝ) ^ 2 + 2 / ((p : ℝ) + 1) ≤ 2 / (p : ℝ) := by
        field_simp <;> nlinarith
      calc
        (∑ q ∈ s, 1 / (q : ℝ) ^ 2) =
            1 / (p : ℝ) ^ 2 + ∑ q ∈ s.erase p, 1 / (q : ℝ) ^ 2 :=
          (Finset.add_sum_erase s (fun q => 1 / (q : ℝ) ^ 2) hp).symm
        _ ≤ 1 / (p : ℝ) ^ 2 + 2 / ((p : ℝ) + 1) :=
          add_le_add le_rfl (by simpa using htail)
        _ ≤ 2 / (p : ℝ) := hstep
        _ ≤ 2 / (a : ℝ) := div_le_div_of_nonneg_left (by norm_num)
          (by exact_mod_cast ha) (by exact_mod_cast hap)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity

theorem repeated_small (j k : ℕ) (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ^ 2 * ((repeated j X k).card : ℝ) ≤ ε * (X : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop N,
      rough_log_tail j hj (ε := ε / 6) (by positivity)] with X hk hXN hlog
  have hlarge : Real.exp 1 ≤ (X : ℝ) := hN.le.trans (by exact_mod_cast hXN)
  have h1 := Real.log_le_log (Real.exp_pos _) hlarge
  rw [Real.log_exp] at h1
  have hpow : Real.log (X : ℝ) ^ 2 ≤ Real.log (X : ℝ) ^ 4 :=
    pow_le_pow_right₀ h1 (by decide)
  let s := squareIndices j X
  have htail : Real.log (X : ℝ) ^ 2 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ ε / 3 := by
    by_cases hne : s.Nonempty
    · let p := s.min' hne
      have hp : p ∈ s := s.min'_mem hne
      have hpi : p ∈ Finset.Icc 2 (3 * X) ∧ X < p ^ j := Finset.mem_filter.mp hp
      have hp2 := (Finset.mem_Icc.mp hpi.1).1
      have hp0 : 0 < p := by omega
      have hpr : 0 < (p : ℝ) := by exact_mod_cast hp0
      have hsum := reciprocal_squares s.card s p le_rfl hp0 (fun q hq => s.min'_le q hq)
      calc
        _ ≤ (ε / 6 * (p : ℝ)) * (2 / (p : ℝ)) :=
          mul_le_mul (hpow.trans (hlog p hpi.2)) hsum
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ε / 3 := by field_simp <;> ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
      positivity
  calc
    _ ≤ Real.log (X : ℝ) ^ 2 * (3 * (X : ℝ) * ∑ p ∈ s, 1 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (repeated_count (j := j) hk) (sq_nonneg _)
    _ = 3 * (X : ℝ) * (Real.log (X : ℝ) ^ 2 * ∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by ring
    _ ≤ 3 * (X : ℝ) * (ε / 3) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ε * (X : ℝ) := by ring

end MasterPackage.HardyLittlewood.RoughFourth
