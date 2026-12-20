import Mathlib

/-!
# A uniform mean bound for nonnegative divisor weights

Counting multiples costs at most N/d. For the inverse square-root
weight, a telescoping inequality then gives the explicit constant 4.
-/

set_option autoImplicit false

namespace FrontierPrime

private theorem multiples_card_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter fun n => d ∣ n).card ≤ N / d := by
  have hsub : ((Finset.Icc 1 N).filter fun n => d ∣ n) ⊆
      (Finset.Icc 1 (N / d)).image (fun k : ℕ => d * k) := by
    intro n hn
    obtain ⟨hin, hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨k, rfl⟩ := hdiv
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hin
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h
      have hk : k = 0 := by omega
      simp [hk] at hpos
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [Nat.mul_comm]
      exact hle
  calc
    _ ≤ ((Finset.Icc 1 (N / d)).image (fun k : ℕ => d * k)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_image_le
    _ = N / d := by simp [Nat.card_Icc]

/-- Interchange the divisor and integer sums and bound the count of
multiples separately for each divisor. -/
theorem sum_divisor_weight_le (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, a d) ≤
      (∑ d ∈ Finset.Icc 1 N, a d / (d : ℝ)) * (N : ℝ) := by
  have hrow (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∑ d ∈ n.divisors, a d) =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then a d else 0 := by
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hn
    have he : n.divisors = (Finset.Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans hle⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [he, Finset.sum_filter]
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ n then a d else 0 := Finset.sum_congr rfl hrow
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if d ∣ n then a d else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd1)
      have hcard : ((((Finset.Icc 1 N).filter fun n => d ∣ n).card : ℕ) : ℝ) ≤
          (N : ℝ) / (d : ℝ) := by
        refine le_trans (b := ((N / d : ℕ) : ℝ)) ?_ ?_
        · exact_mod_cast multiples_card_le N d hd1
        · apply (le_div_iff₀ hd0).mpr
          exact_mod_cast Nat.div_mul_le_self N d
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (ha d)).trans_eq (by ring)

noncomputable def divisorPrice (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (Real.sqrt (d : ℝ))⁻¹

private theorem inv_sqrt_step (d : ℕ) (hd : 1 ≤ d) :
    (Real.sqrt (d : ℝ))⁻¹ / (d : ℝ) ≤
      4 * ((Real.sqrt (d : ℝ))⁻¹ - (Real.sqrt ((d + 1 : ℕ) : ℝ))⁻¹) := by
  let x := Real.sqrt (d : ℝ)
  let y := Real.sqrt ((d + 1 : ℕ) : ℝ)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hx : 0 < x := Real.sqrt_pos.2 hd0
  have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hx2 : x ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
  have hy2 : y ^ 2 = (d : ℝ) + 1 := by
    unfold y
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ)),
      Nat.cast_add, Nat.cast_one]
  have hbound : y * (x + y) ≤ 4 * (d : ℝ) := by
    nlinarith only [hx2, hy2, hd1, sq_nonneg (x - y)]
  have hid : x⁻¹ - y⁻¹ = 1 / (x * y * (x + y)) := by
    apply (eq_div_iff (by positivity : x * y * (x + y) ≠ 0)).mpr
    calc
      _ = y ^ 2 - x ^ 2 := by field_simp <;> ring
      _ = 1 := by linarith
  change x⁻¹ / (d : ℝ) ≤ 4 * (x⁻¹ - y⁻¹)
  calc
    _ = 1 / (x * (d : ℝ)) := by field_simp <;> ring
    _ ≤ 4 / (x * y * (x + y)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < x * (d : ℝ))
        (by positivity : 0 < x * y * (x + y))).mpr
      calc
        _ = x * (y * (x + y)) := by ring
        _ ≤ x * (4 * (d : ℝ)) := mul_le_mul_of_nonneg_left hbound hx.le
        _ = _ := by ring
    _ = _ := by rw [hid]; ring

private theorem inv_sqrt_sum (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (Real.sqrt (d : ℝ))⁻¹ / (d : ℝ)) +
      4 * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ≤ 4 := by
  induction N with
  | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
      simp
  | succ N ih =>
      have he : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [he, Finset.sum_insert hnot]
      linarith only [ih, inv_sqrt_step (N + 1) (by omega)]

theorem divisorPrice_sum_le_four_mul (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorPrice n) ≤ 4 * (N : ℝ) := by
  refine (sum_divisor_weight_le (fun d => (Real.sqrt (d : ℝ))⁻¹)
    (fun _ => by positivity) N).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have htail : 0 ≤ 4 * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ := by positivity
  exact (le_add_of_nonneg_right htail).trans (inv_sqrt_sum N)

theorem divisorPrice_sum : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (∑ n ∈ Finset.Icc 1 N, divisorPrice n) ≤ C * (N : ℝ) :=
  ⟨4, by norm_num, divisorPrice_sum_le_four_mul⟩

end FrontierPrime
