import CollatzDeltaOne.Positive.Single.Stopped.Spine.Law

/-!
Project the stopped density to every lower rank. At finite horizons
we first exclude words of weight below the higher rank on both sides.
They have vanishing total payment. On every other word exactly one
lift of a passing residue passes the higher test.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem affine_digit (a c d v : ℕ) (hc : Nat.Coprime (3^d) c) :
    ∃ i < 3^d, a + c*i ≡ v [MOD 3^d] := by
  let f := fun i : ℕ => (a + c*i) % 3^d
  have hi : Set.InjOn f ↑(range (3^d)) := by
    intro i hi j hj hij
    have h : a + c*i ≡ a + c*j [MOD 3^d] := hij
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a h)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range (3^d)).image f = range (3^d) := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).symm.le
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hv : v % 3^d ∈ (range (3^d)).image f := by
    rw [he]
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨i,hi,h⟩ := mem_image.mp hv
  exact ⟨i,mem_range.mp hi,h⟩

theorem unique_lift {n r y : ℕ} (d : ℕ) (w : Word n) (hw : OnClass r y w) :
    ∃ i < 3^d, OnClass (r+d) (y + 3^r*i) w ∧
      ∀ k < 3^d, OnClass (r+d) (y + 3^r*k) w → k = i := by
  let a := 2^n*y
  have hc : Nat.Coprime (3^d) (2^n) :=
    ((show Nat.Coprime 3 2 by decide).pow_left d).pow_right n
  have hm : a % 3^r = offset w % 3^r := hw
  obtain ⟨i,hi,h⟩ := affine_digit (a / 3^r) (2^n) d (offset w / 3^r) hc
  have h₁ := (h.mul_left' (3^r)).add_left (a % 3^r)
  have hl : a % 3^r + 3^r * (a / 3^r + 2^n * i) = 2^n * (y + 3^r*i) := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
    unfold a
    ring
  have hr : a % 3^r + 3^r * (offset w / 3^r) = offset w := by
    rw [hm, Nat.mod_add_div]
  rw [hl,hr,← pow_add] at h₁
  refine ⟨i,hi,h₁,?_⟩
  intro k hk hk'
  have h₂ : 2^n * (y + 3^r*k) ≡ 2^n * (y + 3^r*i) [MOD 3^(r+d)] :=
    Nat.ModEq.trans hk' h₁.symm
  have h₃ := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left (r+d)).pow_right n).gcd_eq_one h₂
  rw [pow_add] at h₃
  exact (Nat.ModEq.mul_left_cancel' (by positivity : 3^r ≠ (0:ℕ))
    (Nat.ModEq.add_left_cancel' y h₃)).eq_of_lt_of_lt hk hi

theorem lower_class {n r d y : ℕ} (i : ℕ) (w : Word n)
    (h : OnClass (r+d) (y + 3^r*i) w) : OnClass r y w := by
  have hd : 3^r ∣ (3:ℕ)^(r+d) := pow_dvd_pow _ (Nat.le_add_right _ _)
  have he : y + 3^r*i ≡ y [MOD 3^r] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl y)
  exact (he.mul_left (2^n)).symm.trans (Nat.ModEq.of_dvd hd h)

def completedPay {n : ℕ} (s j y : ℕ) (w : Word n) : ℝ :=
  if s ≤ wt w then pay j y w else 0

def completedMass (s j y n : ℕ) : ℝ := ∑ w : Word n, completedPay s j y w

theorem completed_bounds {s j : ℕ} (hj : j ≤ s) (y n : ℕ) :
    finiteMass j y n - 6^s * (3/4:ℝ)^n ≤ completedMass s j y n ∧
    completedMass s j y n ≤ finiteMass j y n := by
  have hn (w : Word n) : 0 ≤ pay j y w := by unfold pay; split <;> positivity
  have h₁ (w : Word n) : pay j y w ≤
      completedPay s j y w + ((6:ℝ)^s / 2^n) * (1/2:ℝ)^wt w := by
    unfold completedPay
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      rw [zero_add]
      calc
        _ ≤ (3:ℝ)^j / 2^n := by unfold pay; split <;> first | exact le_rfl | positivity
        _ ≤ (3:ℝ)^s / 2^n :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
        _ = ((6:ℝ)^s / 2^n) * (1/2:ℝ)^s := by
          rw [div_mul_eq_mul_div, ← mul_pow, show (6:ℝ)*(1/2) = 3 by norm_num]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_ge h)) (by positivity)
  constructor
  · have hh := sum_le_sum (s := univ) (fun w _ => h₁ w)
    rw [sum_add_distrib, ← mul_sum, weight_moment, div_mul_eq_mul_div,
      mul_div_assoc, ← div_pow, show ((1:ℝ)+1/2)/2 = 3/4 by norm_num] at hh
    exact sub_le_iff_le_add.mpr hh
  · unfold completedMass finiteMass
    exact sum_le_sum fun w _ => by
      unfold completedPay
      split
      · exact le_rfl
      · exact hn w

theorem completed_limit {s j : ℕ} (hj : j ≤ s) (y : ℕ) :
    Tendsto (completedMass s j y) atTop (𝓝 (stopped y j)) := by
  have h₀ : Tendsto (fun n : ℕ => (3/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₁ := (finite_limit j y).sub (h₀.const_mul ((6:ℝ)^s))
  rw [mul_zero,sub_zero] at h₁
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ (finite_limit j y)
    (fun n => (completed_bounds hj y n).1) (fun n => (completed_bounds hj y n).2)

private theorem completed_lifts {n : ℕ} (r d y : ℕ) (w : Word n) :
    (∑ i ∈ range (3^d), completedPay (r+d) (r+d) (y + 3^r*i) w) =
      (3:ℝ)^d * completedPay (r+d) r y w := by
  by_cases hs : r+d ≤ wt w
  · have hr : r ≤ wt w := (Nat.le_add_right _ _).trans hs
    have hp (i : ℕ) (hi : Pass (r+d) (y + 3^r*i) w) : Pass r y w :=
      ⟨hi.1,fun _ => lower_class i w (hi.2 hs)⟩
    by_cases h : Pass r y w
    · obtain ⟨i,hi,hi',hu⟩ := unique_lift d w (h.2 hr)
      have hh : Pass (r+d) (y + 3^r*i) w := ⟨h.1,fun _ => hi'⟩
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · rw [completedPay, if_pos hs, pay, if_pos hh, completedPay, if_pos hs,
          pay, if_pos h, pow_add]
        ring
      · intro k hk hki
        have hn : ¬Pass (r+d) (y + 3^r*k) w :=
          fun h' => hki (hu k (mem_range.mp hk) (h'.2 hs))
        rw [completedPay,if_pos hs,pay,if_neg hn]
    · have he : completedPay (r+d) r y w = 0 := by
        rw [completedPay, if_pos hs, pay, if_neg h]
      rw [he,mul_zero]
      apply sum_eq_zero
      intro i _
      rw [completedPay,if_pos hs,pay,if_neg (mt (hp i) h)]
  · simp only [completedPay, if_neg hs, sum_const_zero, mul_zero]

theorem stopped_lifts (r d y : ℕ) :
    (∑ i ∈ range (3^d), stopped (y + 3^r*i) (r+d)) = (3:ℝ)^d * stopped y r := by
  have ht := tendsto_finsetSum (range (3^d)) (fun i _ =>
    completed_limit (le_refl (r+d)) (y + 3^r*i))
  have hu := (completed_limit (Nat.le_add_right r d) y).const_mul ((3:ℝ)^d)
  refine tendsto_nhds_unique ht (hu.congr' (Eventually.of_forall ?_))
  intro n
  change (3:ℝ)^d * completedMass (r+d) r y n =
    ∑ i ∈ range (3^d), completedMass (r+d) (r+d) (y + 3^r*i) n
  unfold completedMass
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun w _ => (completed_lifts r d y w).symm

/-- Only variation among the lifts of the selected site enters NC113. -/
theorem stopped_difference {r t : ℕ} (h : r ≤ t) (y : ℕ) :
    stopped y t - stopped y r = stopped y t -
      (∑ i ∈ range (3^(t-r)), stopped (y + 3^r*i) t) / (3:ℝ)^(t-r) := by
  have he := stopped_lifts r (t-r) y
  rw [Nat.add_sub_of_le h] at he
  rw [he,mul_div_cancel_left₀ _ (by positivity : (3:ℝ)^(t-r) ≠ 0)]

#print axioms stopped_lifts
#print axioms stopped_difference
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
