import URHStage01.main

/-! No limiting sample or analytic tail estimate enters this comparison.
Combine the signed floors, then telescope the unrounded finite sums. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C10
open URHConditional URHConditional.Registry URHConditional.StageOne

private theorem floor_div_gap (t : ℝ) (q : ℤ) (hq : 0 < q) :
    0 ≤ t / (q : ℝ) - ((⌊t⌋ / q : ℤ) : ℝ) ∧
    t / (q : ℝ) - ((⌊t⌋ / q : ℤ) : ℝ) ≤ 1 := by
  have he := Int.emod_add_mul_ediv ⌊t⌋ q
  have hlo : q * (⌊t⌋ / q) ≤ ⌊t⌋ :=
    (le_add_of_nonneg_left (Int.emod_nonneg _ hq.ne')).trans he.le
  have hhi : ⌊t⌋ + 1 ≤ q * (⌊t⌋ / q + 1) := by
    rw [mul_add, mul_one]
    have hr := Int.emod_lt_of_pos ⌊t⌋ hq
    have hsucc : ⌊t⌋ % q + 1 ≤ q := by omega
    linarith only [hsucc, he]
  have hlo' : (q : ℝ) * ((⌊t⌋ / q : ℤ) : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hlo
  have hhi' : (⌊t⌋ : ℝ) + 1 ≤ (q : ℝ) * (((⌊t⌋ / q : ℤ) : ℝ) + 1) := by
    exact_mod_cast hhi
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rw [sub_nonneg, le_div_iff₀ hq', mul_comm]
    exact hlo'.trans (Int.floor_le _)
  · rw [sub_le_iff_le_add, div_le_iff₀ hq']
    linarith only [hhi', Int.lt_floor_add_one t]

private def segment (x : Row) (m i : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 m, x.coeff r / (r : ℝ)^(6+i)

private def raw (x : Row) (m i : ℕ) : ℝ :=
  (((x.code.bias : ℚ) * URHConditional.harmonic (6+i) : ℚ) : ℝ) +
    (((x.code.pole : ℚ) / (5+(i : ℚ)) : ℚ) : ℝ) - segment x m i

private theorem rounding (x : Row) (m i : ℕ) (hm : 2 ≤ m) :
    |(sample x.code m i : ℝ) - raw x m i| ≤ 1 / (m : ℝ)^3 := by
  let A : ℚ := (m : ℚ)^4 * x.code.bias * URHConditional.harmonic (6+i)
  let B : ℚ := (m : ℚ)^4 * x.code.pole / (5+(i : ℚ))
  let t (r : ℕ) := (m : ℝ)^4 * x.coeff r / (r : ℝ)^(6+i)
  let u (r : ℕ) := x.code.digit m r / (r : ℤ)^(6+i)
  let J := Finset.Icc 2 m
  have hq : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℝ) < m := by linarith
  have ht (r : ℕ) (hr : r ∈ J) : 0 ≤ t r - (u r : ℝ) ∧ t r - (u r : ℝ) ≤ 1 := by
    have hrp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1
    have h := floor_div_gap ((m : ℝ)^4 * x.coeff r) ((r : ℤ)^(6+i)) (by positivity)
    rw [Int.cast_pow, Int.cast_natCast] at h
    exact h
  have htl : 0 ≤ ∑ r ∈ J, (t r - (u r : ℝ)) :=
    Finset.sum_nonneg fun r hr => (ht r hr).1
  have htu : (∑ r ∈ J, (t r - (u r : ℝ))) ≤ (m : ℝ) := by
    have hc : J.card ≤ m := by dsimp [J]; rw [Nat.card_Icc]; omega
    calc
      _ ≤ ∑ _r ∈ J, (1 : ℝ) := Finset.sum_le_sum fun r hr => (ht r hr).2
      _ = (J.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hseg : (∑ r ∈ J, t r) = (m : ℝ)^4 * segment x m i := by
    unfold segment
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_div_assoc _ _ _
  have he : (sample x.code m i : ℝ) - raw x m i =
      ((⌊A⌋ : ℝ) - (A : ℝ) + ((⌊B⌋ : ℝ) - (B : ℝ)) +
        ∑ r ∈ J, (t r - (u r : ℝ))) / (m : ℝ)^4 := by
    rw [Finset.sum_sub_distrib, hseg]
    unfold sample word raw
    dsimp only [J, u, A, B]
    push_cast
    field_simp <;> ring
  have lower (z : ℚ) : (⌊z⌋ : ℝ) ≤ (z : ℝ) :=
    Rat.intCast_le_cast.mpr (Int.floor_le z)
  have upper (z : ℚ) : (z : ℝ) < (⌊z⌋ : ℝ) + 1 := by
    simpa only [Rat.cast_add, Rat.cast_intCast, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one z)
  rw [he, abs_div, abs_of_pos (pow_pos mp 4)]
  rw [show 1 / (m : ℝ)^3 = (m : ℝ) / (m : ℝ)^4 by field_simp]
  apply div_le_div_of_nonneg_right _ (pow_pos mp 4).le
  exact abs_le.mpr ⟨by linarith only [htl,hq,upper A,upper B],
    by linarith only [htu,lower A,lower B]⟩

private theorem tail_step (x : Row) (hs : Size x) (k i : ℕ)
    (hk : x.cutoff ≤ k) :
    |x.coeff (k+1) / ((k : ℝ)+1)^(6+i)| ≤
      (1 / (k : ℝ)^3 - 1 / ((k : ℝ)+1)^3) / 3 := by
  have hd : (x.degree : ℝ) ≤ k := by exact_mod_cast (max_le_iff.mp hk).2
  have hk2 : 2 ≤ k := (max_le_iff.mp hk).1
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hx := hs.2 (k+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hx
  rw [abs_div, abs_of_pos (pow_pos hp1 _)]
  calc
    _ ≤ ((k : ℝ)+1)^2 / ((k : ℝ)+1)^6 := by
      have hnum : |x.coeff (k+1)| ≤ ((k : ℝ)+1)^2 :=
        hx.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hp1.le)
      exact div_le_div₀ (by positivity) hnum (pow_pos hp1 6)
        (pow_le_pow_right₀ (by linarith) (by omega))
    _ = 1 / ((k : ℝ)+1)^4 := by field_simp <;> ring
    _ ≤ _ := by field_simp <;> nlinarith [sq_nonneg (k : ℝ)]

private theorem tail (x : Row) (hs : Size x) (n m i : ℕ)
    (hn : x.cutoff ≤ n) (hnm : n ≤ m) :
    |segment x m i - segment x n i| ≤
      (1 / (n : ℝ)^3 - 1 / (m : ℝ)^3) / 3 := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
    have hi : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have he : segment x (k+1) i =
        x.coeff (k+1) / ((k : ℝ)+1)^(6+i) + segment x k i := by
      unfold segment
      rw [hi, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    rw [he, add_sub_assoc, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add (tail_step x hs k i (hn.trans hnk)) ih).trans
      (le_of_eq (by ring)))

/-- The diagonal scale already pays for the entire change of the finite tail. -/
theorem compare_samples (x : Row) (hs : Size x) {n m : ℕ} (hn : x.cutoff ≤ n)
    (hnm : n ≤ m) (i : ℕ) :
    |sample x.code n i - sample x.code m i| ≤
      4/3 * (1 / (n : ℚ)^3) + 2/3 * (1 / (m : ℚ)^3) := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have h : |(sample x.code n i : ℝ) - (sample x.code m i : ℝ)| ≤
      4/3 * (1 / (n : ℝ)^3) + 2/3 * (1 / (m : ℝ)^3) := by
    have hd : raw x n i - raw x m i = segment x m i - segment x n i := by
      unfold raw
      ring
    have h₁ := rounding x n i hn2
    have h₂ := rounding x m i (hn2.trans hnm)
    have h₃ := tail x hs n m i hn hnm
    rw [← hd] at h₃
    rw [abs_sub_comm] at h₂
    refine (abs_sub_le _ (raw x n i) _).trans ?_
    refine (add_le_add h₁ ((abs_sub_le _ (raw x m i) _).trans (add_le_add h₃ h₂))).trans ?_
    exact le_of_eq (by ring)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

theorem uniform_compare (x : Row) (hs : Size x) {n m : ℕ} (hn : x.cutoff ≤ n)
    (hnm : n ≤ m) (i : ℕ) :
    |sample x.code n i - sample x.code m i| ≤ 2 / (n : ℚ)^3 := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have hp : 0 < n := by omega
  have hle : (n : ℚ) ≤ m := by exact_mod_cast hnm
  have h := one_div_le_one_div_of_le (show (0 : ℚ) < (n : ℚ)^3 by positivity)
    (pow_le_pow_left₀ (by positivity) hle 3)
  refine (compare_samples x hs hn hnm i).trans ?_
  calc
    _ ≤ 4/3 * (1 / (n : ℚ)^3) + 2/3 * (1 / (n : ℚ)^3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))
    _ = _ := by ring

end FRONTIER10B.C10
end
