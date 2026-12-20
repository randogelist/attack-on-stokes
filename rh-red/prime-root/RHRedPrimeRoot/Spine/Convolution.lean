import RHRedPrimeRoot.Spine.Character

/-!
The divisor identity for log and the harmonic character tail turn the
nonvanishing of L(1, χ) into a bound for the Λ-weighted character sum.
All sums here have inclusive integer cutoffs.
-/

noncomputable section
namespace RHRedPrimeRoot

open ArithmeticFunction Finset

/-- Count a pair (d,n) with d dividing n by its quotient m = n/d. -/
theorem divisor_swap {α : Type*} [AddCommMonoid α] (N : ℕ) (F : ℕ → ℕ → α) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d n) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d (d * m) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then F d n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      have hn' := mem_Icc.mp hn
      constructor
      · intro hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          (Nat.divisor_le hd).trans hn'.2⟩, Nat.dvd_of_mem_divisors hd⟩
      · intro hd
        have hn0 : 0 < n := hn'.1
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn0.ne'⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_filter]
      symm
      refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        have h := mem_Icc.mp hm
        have hle : d * m ≤ N := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hd0).mp h.2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 h.1, hle⟩, dvd_mul_right d m⟩
      · exact fun _ _ _ _ he => mul_left_cancel₀ hd0.ne' he
      · intro n hn
        obtain ⟨hn', hdn⟩ := mem_filter.mp hn
        obtain ⟨m, rfl⟩ := hdn
        obtain ⟨hpos, hu⟩ := mem_Icc.mp hn'
        refine ⟨m, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd0).mpr ?_⟩, rfl⟩
        · by_contra! h
          have hm : m = 0 := by omega
          simp [hm] at hpos
        · exact (mul_comm m d).le.trans hu

private theorem weighted_convolution {Q : ℕ} (χ : DirichletCharacter ℂ Q) (N : ℕ) :
    (∑ n ∈ Icc 1 N, χ (n : ZMod Q) * (Real.log n : ℂ) / (n : ℂ)) =
      ∑ d ∈ Icc 1 N, χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ) *
        (∑ m ∈ Icc 1 (N / d), χ (m : ZMod Q) / (m : ℂ)) := by
  let F (d n : ℕ) := χ (n : ZMod Q) * (Λ d : ℂ) / (n : ℂ)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d n := by
      refine sum_congr rfl fun n _ => ?_
      unfold F
      rw [← sum_div, ← mul_sum, ← Complex.ofReal_sum, vonMangoldt_sum]
    _ = _ := by
      rw [divisor_swap N F]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      unfold F
      simp only [Nat.cast_mul, map_mul, div_mul_div_comm]
      ring

/-- The extra 1 in the tail bound gives the denominator N+1 even at N=0. -/
private theorem quotient_bound (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) + 1 ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
  have hn : N + 1 ≤ d * (N / d + 1) := by
    rw [mul_add, mul_one]
    have hv := Nat.mod_add_div N d
    have hr := Nat.mod_lt N hd
    omega
  exact_mod_cast hn

private theorem weighted_tail {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (N d : ℕ) (hd : 0 < d) :
    ‖χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ) *
      ((∑ m ∈ Icc 1 (N / d), χ (m : ZMod Q) / (m : ℂ)) - χ.LFunction 1)‖ ≤
        Λ d * (2 * (Q : ℝ)) / ((N : ℝ) + 1) := by
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  have hcoeff : ‖χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ)‖ ≤ Λ d / (d : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hΛ (χ.norm_le_one _)) (Nat.cast_nonneg d)
  rw [norm_mul]
  refine (mul_le_mul hcoeff (character_tail χ hχ (N / d)) (norm_nonneg _)
    (div_nonneg hΛ (Nat.cast_nonneg _))).trans ?_
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (quotient_bound N d hd)

private theorem convolution_error {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, χ (n : ZMod Q) * (Real.log n : ℂ) / (n : ℂ)) -
      (∑ d ∈ Icc 1 N, χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ)) * χ.LFunction 1‖ ≤
      (Real.log 4 + 4) * (2 * (Q : ℝ)) := by
  have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  rw [Chebyshev.psi, Nat.floor_natCast,
    show Ioc 0 N = Icc 1 N by ext n; simp only [mem_Ioc, mem_Icc]; omega] at hψ
  rw [weighted_convolution, sum_mul, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 N, Λ d * (2 * (Q : ℝ)) / ((N : ℝ) + 1) := by
      refine sum_le_sum fun d hd => ?_
      rw [← mul_sub]
      exact weighted_tail χ hχ N d (mem_Icc.mp hd).1
    _ = (∑ d ∈ Icc 1 N, Λ d) * (2 * (Q : ℝ)) / ((N : ℝ) + 1) := by
      rw [← sum_div, ← sum_mul]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have hc : 0 ≤ Real.log 4 + 4 :=
        add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      calc
        _ ≤ ((Real.log 4 + 4) * ((N : ℝ) + 1)) * (2 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (hψ.trans (mul_le_mul_of_nonneg_left (by linarith) hc)) (by positivity)
        _ = _ := by ring

/-- Boundedness for each fixed nonprincipal character. The constant
depends on χ through the log estimate and the nonzero value L(1,χ). -/
theorem twist_harmonic_bound {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ N : ℕ, ‖∑ d ∈ Icc 1 N, χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := character_log_bound χ hχ
  have hL : 0 < ‖χ.LFunction 1‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hχ)
  refine ⟨(C + (Real.log 4 + 4) * (2 * (Q : ℝ))) / ‖χ.LFunction 1‖, fun N => ?_⟩
  rw [le_div_iff₀ hL, ← norm_mul]
  let S := ∑ d ∈ Icc 1 N, χ (d : ZMod Q) * (Λ d : ℂ) / (d : ℂ)
  let A := ∑ n ∈ Icc 1 N, χ (n : ZMod Q) * (Real.log n : ℂ) / (n : ℂ)
  calc
    _ = ‖A - (A - S * χ.LFunction 1)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A‖ + ‖A - S * χ.LFunction 1‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hC N) (convolution_error χ hχ N)

end RHRedPrimeRoot
