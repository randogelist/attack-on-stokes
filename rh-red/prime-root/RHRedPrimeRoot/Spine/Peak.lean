import RHRedPrimeRoot.Spine.Fixed
import RHRedWeakPNT.Spine.Defs

/-! A bounded error in the fixed-level Mertens sum forces a large
prime-power sum somewhere in every sufficiently wide multiplicative interval. -/

namespace RHRedPrimeRoot

open ArithmeticFunction Filter Finset RHRedWeakPNT

/-- Subtracting the current average cancels the new summand exactly. -/
private theorem peak_step {t u : ℝ} (a v : ℝ) (ht : 0 < t)
    (hu : u ≤ 9 / 10 * t) :
    a + v / (t + 1) - (u + v) / (t + 1) ≤
      a - u / t + 9 / 10 * (Real.log (t + 1) - Real.log t) := by
  have ht1 : 0 < t + 1 := by positivity
  have hlog : 1 / (t + 1) ≤ Real.log (t + 1) - Real.log t := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht ht1)
    rw [Real.log_div ht.ne' ht1.ne'] at h
    have he : 1 / (t + 1) + t / (t + 1) = 1 := by
      rw [← add_div, add_comm 1 t, div_self ht1.ne']
    linarith only [h, he]
  calc
    _ = a - u / t + u / t * (1 / (t + 1)) := by field_simp <;> ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul ((div_le_iff₀ ht).mpr hu) hlog (by positivity) (by norm_num))

theorem fixed_peak (Q : ℕ) [NeZero Q] (hQ : 1 < Q) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ N : ℕ, 1 ≤ N → ∃ j : ℕ, N ≤ j ∧ j ≤ L * N ∧
      (9 : ℝ) / 10 * j ≤ (Q.totient : ℝ) * psiAP Q 1 j := by
  obtain ⟨C, hC⟩ := fixed_mertens Q hQ
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (20 * C + 10))
  have hL0 : 0 < (L : ℝ) := (Real.exp_pos _).trans hL
  have hL1 : 1 ≤ L := Nat.cast_pos.mp hL0
  have hlarge : 20 * C + 10 < Real.log L := (Real.lt_log_iff_exp_lt hL0).mpr hL
  let a (d : ℕ) : ℝ := if d % Q = 1 then (Q.totient : ℝ) * Λ d else 0
  let g (d : ℕ) : ℝ := if d % Q = 1 then (Q.totient : ℝ) * Λ d / (d : ℝ) else 0
  let S (j : ℕ) := ∑ d ∈ Icc 1 j, a d
  let H (j : ℕ) := ∑ d ∈ Icc 1 j, g d
  have hm (j : ℕ) : |H j - Real.log j| ≤ C := hC j
  have hs (j : ℕ) : S j = (Q.totient : ℝ) * psiAP Q 1 j := by
    rw [psiAP, Nat.floor_natCast, mul_sum]
    unfold S
    refine sum_congr rfl fun d _ => ?_
    unfold a
    split_ifs <;> simp
  have hnonneg (j : ℕ) : 0 ≤ S j := by
    unfold S
    refine sum_nonneg fun d _ => ?_
    unfold a
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg
    · exact le_rfl
  have hs_step (j : ℕ) : S (j + 1) = S j + a (j + 1) :=
    Finset.sum_Icc_succ_top (show 1 ≤ j + 1 by omega) a
  have hm_step (j : ℕ) : H (j + 1) = H j + a (j + 1) / ((j : ℝ) + 1) := by
    have hg : g (j + 1) = a (j + 1) / ((j : ℝ) + 1) := by
      unfold g a
      split_ifs <;> simp
    exact (Finset.sum_Icc_succ_top (show 1 ≤ j + 1 by omega) g).trans
      (congrArg (fun z => H j + z) hg)
  refine ⟨L, hL1, ?_⟩
  intro N hN
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNL : N ≤ L * N := by simpa only [one_mul] using Nat.mul_le_mul_right N hL1
  by_contra hnone
  have hsmall (j : ℕ) (hl : N ≤ j) (hu : j ≤ L * N) : S j ≤ (9 : ℝ) / 10 * j := by
    rw [hs]
    exact (lt_of_not_ge fun h => hnone ⟨j, hl, hu, h⟩).le
  have acc (j : ℕ) (hj : N ≤ j) : j ≤ L * N →
      H j - S j / j ≤ H N + 9 / 10 * (Real.log j - Real.log N) := by
    refine Nat.le_induction ?_ ?_ j hj
    · intro _
      rw [sub_self, mul_zero, add_zero]
      exact sub_le_self _ (div_nonneg (hnonneg N) hN0.le)
    · intro i hi ih htop
      have hu : i ≤ L * N := (Nat.le_succ i).trans htop
      have hi0 : 0 < (i : ℝ) := Nat.cast_pos.mpr (hN.trans hi)
      have hstep := peak_step (H i) (a (i + 1)) hi0 (hsmall i hi hu)
      simp only [hm_step, hs_step, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
      linarith only [hstep, ih hu]
  have htop : 0 < ((L * N : ℕ) : ℝ) := Nat.cast_pos.mpr (hN.trans hNL)
  have hend : S (L * N) / ((L * N : ℕ) : ℝ) ≤ 9 / 10 :=
    (div_le_iff₀ htop).mpr (hsmall _ hNL le_rfl)
  have hratio : Real.log ((L * N : ℕ) : ℝ) = Real.log L + Real.log N := by
    rw [Nat.cast_mul, Real.log_mul hL0.ne' hN0.ne']
  linarith only [acc (L * N) hNL le_rfl, (abs_le.mp (hm (L * N))).1,
    (abs_le.mp (hm N)).2, hend, hratio, hlarge]

end RHRedPrimeRoot
