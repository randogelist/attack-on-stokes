import RRHerglotzFrontier.Spine.E09DyadicCompression

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

theorem harmonic_step (i : ℕ) :
    harmonic (3+(i+1)) - harmonic (3+i) = 1/(4+(i:ℚ)) := by
  have he : Finset.Icc 1 (3+(i+1)) = insert (3+(i+1)) (Finset.Icc 1 (3+i)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold harmonic
  rw [he, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  push_cast
  ring

theorem harmonic_bound (i : ℕ) : 0 ≤ harmonic i ∧ harmonic i ≤ (i:ℚ) := by
  unfold harmonic
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  · calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 i, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro n hn
        have h : (1 : ℚ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact (div_le_iff₀ (by linarith : 0 < (n : ℚ))).mpr (by simpa using h)
      _ = (i : ℚ) := by simp [Nat.card_Icc]

private theorem raw_tel (k : ℕ) :
    (∑ n ∈ Finset.Icc 2 k, 1/(n:ℚ)^2) ≤ 1 := by
  by_cases hk : 1 ≤ k
  · have aux : (∑ n ∈ Finset.Icc 2 k, 1/(n:ℚ)^2) ≤ 1 - 1/(k:ℚ) := by
      induction k, hk using Nat.le_induction with
      | base => rw [Finset.Icc_eq_empty (by decide : ¬ (2:ℕ) ≤ 1), Finset.sum_empty]; norm_num
      | succ k h ih =>
        have he : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
          ext t
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hq : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
        have hterm : 1/((k:ℚ)+1)^2 ≤ 1/(k:ℚ) - 1/((k:ℚ)+1) := by
          field_simp
          <;> nlinarith
        rw [he, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
        linarith only [ih, hterm]
    exact aux.trans (sub_le_self _ (by positivity))
  · rw [Finset.Icc_eq_empty (by omega : ¬ (2:ℕ) ≤ k), Finset.sum_empty]
    norm_num

private theorem raw_digit (L : Input) {H n : ℕ} (h : 2 ≤ n) (hu : n ≤ H) :
    |(L.code.digit H n : ℚ)| ≤ (H:ℚ)^4 * (2 * (L.d:ℚ) * n) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hd : (1:ℝ) ≤ L.d := by exact_mod_cast L.pos
  have h1 : (1:ℝ) ≤ (H:ℝ)^4 * ((L.d:ℝ) * n) := by
    have hc : (1:ℝ) ≤ n := by linarith
    have hdn : (1:ℝ) ≤ (L.d:ℝ) * n :=
      hc.trans (le_mul_of_one_le_left (by positivity) hd)
    exact hdn.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH))
  have hr := (abs_sub_abs_le_abs_sub (L.code.digit H n : ℝ)
    ((H:ℝ)^4 * L.a n)).trans (L.rounding H n h hu)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)^4)] at hr
  have hg := mul_le_mul_of_nonneg_left (L.growth n h) (by positivity : 0 ≤ (H:ℝ)^4)
  have hres : |(L.code.digit H n : ℝ)| ≤ (H:ℝ)^4 * (2 * (L.d:ℝ) * n) := by
    linarith only [h1, hr, hg]
  have hres' : |((L.code.digit H n : ℚ) : ℝ)| ≤
      (((H:ℚ)^4 * (2 * (L.d:ℚ) * n) : ℚ) : ℝ) := by
    push_cast
    exact hres
  exact_mod_cast hres'

theorem raw_cost (L : Input) (m : ℕ) (hp : L.d*m^2 ≤ (prefixSize L m)^4) :
    (∑ n ∈ Finset.Icc 2 (prefixSize L m),
      |(L.code.digit (prefixSize L m) n : ℚ) /
        ((prefixSize L m : ℚ)^4 * (n:ℚ)^3)|) ≤ 2*(L.d : ℚ) := by
  clear hp
  let H := prefixSize L m
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 H, 2 * (L.d:ℚ) * (1/(n:ℚ)^2) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have hp₁ : 0 < n := by omega
      have hp₂ : 0 < H := by omega
      change |(L.code.digit H n : ℚ) / ((H:ℚ)^4 * (n:ℚ)^3)| ≤ _
      rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (H:ℚ)^4 * (n:ℚ)^3)]
      refine (div_le_div_of_nonneg_right (raw_digit L hl hu) (by positivity)).trans ?_
      exact le_of_eq (by field_simp <;> ring)
    _ = 2 * (L.d:ℚ) * ∑ n ∈ Finset.Icc 2 H, 1/(n:ℚ)^2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (L.d:ℚ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (raw_tel H)
        (by positivity : 0 ≤ 2 * (L.d:ℚ))

end URHConditional.RRHerglotzFrontier
end
