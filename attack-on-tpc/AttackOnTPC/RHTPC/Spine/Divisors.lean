import AttackOnTPC.RHTPC.Spine.Definitions

/-! A finite majorant for the large-divisor remainder, without cancellation. -/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

theorem divisor_H_nonneg (n : ℕ) : 0 ≤ H n := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem divisor_H_mono {m n : ℕ} (hmn : m ≤ n) : H m ≤ H n := by
  unfold H
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans hmn⟩

theorem divisor_le_sq (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)

theorem divisor_abs_h {n N : ℕ} (hn : n ≤ N) : |h n| ≤ H (N ^ 2) := by
  have hn' := divisor_H_mono (divisor_le_sq n)
  rw [h, abs_of_nonneg (sub_nonneg.mpr hn')]
  exact (sub_le_self _ (divisor_H_nonneg n)).trans
    (divisor_H_mono (Nat.pow_le_pow_left hn 2))

theorem divisor_abs_mob (d : ℕ) : |mob d| ≤ 1 := by
  unfold mob
  rw [← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

private theorem start_le_bound {X p : ℕ} (hp : p ∈ starts X) : p + 2 ≤ X + 2 := by
  unfold starts at hp
  exact Nat.add_le_add_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 2

/-- The quotient map injects each divisor fiber into a positive integer interval. -/
private theorem divisor_fiber_bound (X d : ℕ) (hd : 0 < d) :
    (((starts X).filter (fun p => d ∣ p + 2)).card : ℝ) ≤
      ((X : ℝ) + 2) * (d : ℝ)⁻¹ := by
  have hc : ((starts X).filter (fun p => d ∣ p + 2)).card ≤
      (Finset.Icc 1 ((X + 2) / d)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p + 2) / d) ?_ ?_
    · intro p hp
      change p ∈ (starts X).filter (fun n => d ∣ n + 2) at hp
      obtain ⟨hpX, hpd⟩ := Finset.mem_filter.mp hp
      change (p + 2) / d ∈ Finset.Icc 1 ((X + 2) / d)
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hd, ?_⟩
      rw [Nat.le_div_iff_mul_le hd, Nat.div_mul_cancel hpd]
      exact start_le_bound hpX
    · intro p hp q hq heq
      change p ∈ (starts X).filter (fun n => d ∣ n + 2) at hp
      change q ∈ (starts X).filter (fun n => d ∣ n + 2) at hq
      have hmul := congrArg (fun t : ℕ => t * d) heq
      change (p + 2) / d * d = (q + 2) / d * d at hmul
      rw [Nat.div_mul_cancel (Finset.mem_filter.mp hp).2,
          Nat.div_mul_cancel (Finset.mem_filter.mp hq).2] at hmul
      exact Nat.add_right_cancel hmul
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [← div_eq_mul_inv, le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc

theorem divisor_count_bound (X : ℕ) :
    (∑ p ∈ starts X, ((largeDivisors X p).card : ℝ)) ≤
      ((X : ℝ) + 2) * H (X + 2) := by
  calc
    _ ≤ ∑ p ∈ starts X, ∑ d ∈ Finset.Icc 1 (X + 2),
          if d ∣ p + 2 then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum ?_
      intro p hp
      have hs : largeDivisors X p ⊆
          (Finset.Icc 1 (X + 2)).filter (fun d => d ∣ p + 2) := by
        intro d hd
        unfold largeDivisors at hd
        have hmem := (Finset.mem_filter.mp hd).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hmem,
            (Nat.divisor_le hmem).trans (start_le_bound hp)⟩,
            Nat.dvd_of_mem_divisors hmem⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card hs
    _ = ∑ d ∈ Finset.Icc 1 (X + 2), ∑ p ∈ starts X,
          if d ∣ p + 2 then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [H, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact divisor_fiber_bound X d (Finset.mem_Icc.mp hd).1

private theorem divisor_row_bound (X p : ℕ) (hp : p ∈ starts X) :
    |h p * ∑ d ∈ largeDivisors X p, mob d * h d| ≤
      ((largeDivisors X p).card : ℝ) * H ((X + 2) ^ 2) ^ 2 := by
  let M := H ((X + 2) ^ 2)
  have hM : 0 ≤ M := divisor_H_nonneg _
  have hpm : |h p| ≤ M := divisor_abs_h ((Nat.le_add_right p 2).trans (start_le_bound hp))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ largeDivisors X p, M ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro d hd
      unfold largeDivisors at hd
      have hdm : |h d| ≤ M := divisor_abs_h
        ((Nat.divisor_le (Finset.mem_filter.mp hd).1).trans (start_le_bound hp))
      have hprod : |mob d| * |h d| ≤ M := by
        simpa only [one_mul] using mul_le_mul (divisor_abs_mob d) hdm
          (abs_nonneg (h d)) (show (0 : ℝ) ≤ 1 by norm_num)
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul hpm hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, M]

/-- Absolute control of the remainder holds at every natural cutoff. -/
theorem abs_R_le (X : ℕ) : |R X| ≤ ((X : ℝ) + 2) * H ((X + 2) ^ 2) ^ 3 := by
  unfold R
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ starts X, ((largeDivisors X p).card : ℝ) * H ((X + 2) ^ 2) ^ 2 :=
      Finset.sum_le_sum fun p hp => divisor_row_bound X p hp
    _ = (∑ p ∈ starts X, ((largeDivisors X p).card : ℝ)) * H ((X + 2) ^ 2) ^ 2 :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (((X : ℝ) + 2) * H ((X + 2) ^ 2)) * H ((X + 2) ^ 2) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (divisor_count_bound X).trans
        (mul_le_mul_of_nonneg_left (divisor_H_mono (divisor_le_sq _)) (by positivity))
    _ = _ := by ring

end AttackOnTPC.RHTPC
