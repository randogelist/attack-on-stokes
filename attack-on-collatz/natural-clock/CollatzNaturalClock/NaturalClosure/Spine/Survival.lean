import CollatzNaturalClock.NaturalClosure.Spine.Parity

namespace CollatzNaturalClock.BX106e

open CollatzNaturalClock.BX106 CollatzNaturalClock.BX106a

set_option autoImplicit false
set_option maxHeartbeats 1000000

def below (s k : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i ≤ k → 20 * u (2*i) ≤ 21*i+s

noncomputable def testBelow (s k : ℕ) (u : ℕ → ℕ) : ℕ := by
  classical
  exact if below s k u then 1 else 0

noncomputable def live (s k : ℕ) := walk k (testBelow s k)

private theorem push_test (a b s k : ℕ) (u : ℕ → ℕ) (hu : u 0 = 0) :
    testBelow s (k+1) (push a (push b u)) =
    if 20*(a+b) ≤ s+21 then testBelow (s+21-20*(a+b)) k u else 0 := by
  classical
  have hh : below s (k+1) (push a (push b u)) ↔
      20*(a+b) ≤ s+21 ∧ below (s+21-20*(a+b)) k u := by
    constructor
    · intro h
      have ht := h 1 (by omega)
      change 20 * (a + (b + u 0)) ≤ 21*1 + s at ht
      rw [hu] at ht
      refine ⟨by omega, ?_⟩
      intro i hi
      have hl := h (i+1) (by omega)
      rw [show 2*(i+1) = 2*i+1+1 by omega, push, push] at hl
      omega
    · rintro ⟨ht,h⟩ i hi
      cases i with
      | zero => simp [push]
      | succ i =>
        rw [show 2*(i+1) = 2*i+1+1 by omega, push, push]
        have := h i (by omega)
        omega
  unfold testBelow
  by_cases h : 20*(a+b) ≤ s+21 <;> simp [hh, h]

theorem live_step (s k : ℕ) :
    live s (k+1) = live (s+21) k + 2 * live (s+1) k +
      (if 19 ≤ s then live (s-19) k else 0) := by
  have branch (a b : ℕ) :
      walk k (fun u => testBelow s (k+1) (push a (push b u))) =
        if 20*(a+b) ≤ s+21 then live (s+21-20*(a+b)) k else 0 := by
    unfold live walk
    by_cases h : 20*(a+b) ≤ s+21
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro z _
      change testBelow s (k+1) (push a (push b (suffix (2*k) z))) =
        testBelow (s+21-20*(a+b)) k (suffix (2*k) z)
      rw [push_test a b s k (suffix (2*k) z) (by simp [suffix]), if_pos h]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro z _
      change testBelow s (k+1) (push a (push b (suffix (2*k) z))) = 0
      rw [push_test a b s k (suffix (2*k) z) (by simp [suffix]), if_neg h]
  have h₀ := branch 0 0
  have h₁ := branch 0 1
  have h₂ := branch 1 0
  have h₃ := branch 1 1
  rw [if_pos (show 20*(0+0) ≤ s+21 by omega), show s+21-20*(0+0) = s+21 by omega] at h₀
  rw [if_pos (show 20*(0+1) ≤ s+21 by omega), show s+21-20*(0+1) = s+1 by omega] at h₁
  rw [if_pos (show 20*(1+0) ≤ s+21 by omega), show s+21-20*(1+0) = s+1 by omega] at h₂
  rw [show s+21-20*(1+1) = s-19 by omega] at h₃
  change walk (k+1) (testBelow s (k+1)) = _
  rw [split_pair, h₀, h₁, h₂, h₃]
  by_cases h : 19 ≤ s
  · rw [if_pos (show 20*(1+1) ≤ s+21 by omega),if_pos h]; omega
  · rw [if_neg (show ¬ 20*(1+1) ≤ s+21 by omega),if_neg h]; omega

private theorem combine_branches {V a b w R x y z : ℝ}
    (ha : V ≤ a + R*x*V) (hb : V ≤ b + R*y*V) (hw : V ≤ w + R*z*V)
    (ht : (x+2*y+z)*(R*V) ≤ 4*(R*V)) :
    V*4 ≤ a+2*b+w + R*(V*4) := by
  calc
    _ = V + (V+V) + V := by ring
    _ ≤ (a + R*x*V) + ((b + R*y*V) + (b + R*y*V)) + (w + R*z*V) :=
      add_le_add (add_le_add ha (add_le_add hb hb)) hw
    _ = a+2*b+w + (x+2*y+z)*(R*V) := by ring
    _ ≤ a+2*b+w + 4*(R*V) := add_le_add le_rfl ht
    _ = _ := by ring

/-- Rational exponential barrier. Using slack in twentieths avoids
    fractional powers. The four branch multipliers sum to at most four. -/
theorem live_bound (s k : ℕ) :
    (4:ℝ)^k ≤ (live s k : ℝ) + (100/101:ℝ)^s * 4^k := by
  let r : ℝ := 100 / 101
  have hr : 0 < r := by norm_num [r]
  have hr' : r ≤ 1 := by norm_num [r]
  have hav : r^21 + 2*r + (101/100:ℝ)^19 ≤ 4 := by norm_num [r]
  change (4:ℝ)^k ≤ (live s k : ℝ) + r^s * 4^k
  induction k generalizing s with
  | zero =>
    have hv : live s 0 = 1 := by
      classical
      have hb : below s 0 (suffix 0 0) := by
        intro i hi
        simp [suffix,oddCount]
      change (∑ z ∈ Finset.range 1, testBelow s 0 (suffix 0 z)) = 1
      rw [Finset.sum_range_one]
      unfold testBelow
      exact if_pos hb
    rw [hv]
    simp only [pow_zero,Nat.cast_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    let w := if 19 ≤ s then live (s-19) k else 0
    have hh : (4:ℝ)^k ≤ (w : ℝ) + (r^s * (101/100:ℝ)^19) * 4^k := by
      by_cases hs : 19 ≤ s
      · have he : r^s * (101/100:ℝ)^19 = r^(s-19) := by
          calc
            _ = (r^(s-19) * r^19) * (101/100:ℝ)^19 := by
              rw [← pow_add, Nat.sub_add_cancel hs]
            _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [r]
        rw [he,show w = live (s-19) k from if_pos hs]
        exact ih (s-19)
      · have hu : (1:ℝ) ≤ r^s * (101/100:ℝ)^19 := by
          calc
            _ = r^19 * (101/100:ℝ)^19 := by rw [← mul_pow]; norm_num [r]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hr.le hr' (by omega : s ≤ 19)) (by positivity)
        exact le_trans (le_mul_of_one_le_left (by positivity) hu)
          (le_add_of_nonneg_left (by positivity))
    have ht := mul_le_mul_of_nonneg_right hav (show 0 ≤ r^s * 4^k by positivity)
    have h₀ := ih (s+21)
    have h₁ := ih (s+1)
    rw [pow_add r s 21] at h₀
    rw [pow_succ r s] at h₁
    rw [live_step, pow_succ (4:ℝ) k]
    change _ ≤ ((live (s+21) k + 2 * live (s+1) k + w : ℕ) : ℝ) + _
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact combine_branches h₀ h₁ hh ht

private theorem live_mono {s t : ℕ} (h : s ≤ t) (k : ℕ) : live s k ≤ live t k := by
  classical
  unfold live walk
  apply Finset.sum_le_sum
  intro z _
  unfold testBelow
  by_cases hs : below s k (suffix (2*k) z)
  · have ht : below t k (suffix (2*k) z) := fun i hi =>
      (hs i hi).trans (Nat.add_le_add le_rfl h)
    rw [if_pos hs,if_pos ht]
  · rw [if_neg hs]; exact Nat.zero_le _

private theorem reserve (k : ℕ) : 4^k ≤ 6 * live 21 k := by
  have hu : (100/101:ℝ)^21 ≤ 5/6 := by norm_num
  have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ (4:ℝ)^k by positivity)
  have he : (4:ℝ)^k ≤ 6 * (live 21 k : ℝ) := by linarith only [live_bound 21 k,hv]
  exact_mod_cast he

theorem live_zero (k : ℕ) : 4^k ≤ 12 * live 0 k + 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := live_mono (show 0 ≤ 1 by decide) k
    have hu := reserve k
    rw [live_step, pow_succ (4:ℕ) k, pow_succ (2:ℕ) k]
    rw [if_neg (by decide : ¬19 ≤ (0:ℕ)), add_zero, zero_add, zero_add]
    omega

theorem fair_include (B k : ℕ) : live 0 k ≤ (fairWords B k).card + 1 := by
  classical
  let F := insert 0 (fairWords B k)
  have hi : live 0 k ≤ F.card := by
    unfold live walk testBelow
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz,ht⟩ := Finset.mem_filter.mp hz
    by_cases h : z = 0
    · exact Finset.mem_insert.mpr (.inl h)
    have hu : z < 2^(2*k) := by
      rw [pow_mul]
      exact Finset.mem_range.mp hz
    have hp := positive_of_nonzero hu h
    refine Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨hz,hp,unit_of_positive _ _ hp,?_⟩))
    intro i hi
    have hs := ht i (by omega)
    rw [suffix_pair] at hs
    omega
  exact hi.trans (Finset.card_insert_le _ _)

theorem survival (B : ℕ) : Survival B 13 5 := by
  intro k hk
  have hp : 32 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have hq : 32 * 2^k ≤ (4:ℕ)^k := by
    calc
      _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ hp
      _ = _ := (mul_pow (2:ℕ) 2 k).symm.trans
        (congrArg (fun t : ℕ => t^k) (by decide : (2:ℕ)*2 = 4))
  have hl := live_zero k
  have hf := fair_include B k
  omega

end CollatzNaturalClock.BX106e
