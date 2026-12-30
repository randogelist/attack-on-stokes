import CollatzDeltaOne.Positive.TowardOne.Window

/-!
The next base-four digit of the initial state separates successors of
a fixed prefix. Unrolling the carry recurrence gives the exact difference
up to a multiple of the denominator. This multiple has a known factor of
four for each common digit and is nonzero at the first differing digit.
-/
namespace CollatzDeltaOne.Positive.TowardOne.Fan
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def key (k : ℕ) (b : ℕ → ℤ) := b 0 % (4:ℤ)^k

theorem children {k : ℕ} (S : Finset ℤ)
    (hp : ∀ a ∈ S, ∀ b ∈ S, a % (4:ℤ)^k = b % (4:ℤ)^k)
    (hr : ∀ a ∈ S, 0 ≤ a ∧ a < 4^(k+1)) : S.card ≤ 4 := by
  let f (a : ℤ) := (a / 4^k).toNat
  have h4 : 0 < (4:ℤ)^k := by positivity
  have hinj : Set.InjOn f (↑S : Set ℤ) := by
    intro a ha b hb he
    have ha' := Int.ediv_nonneg (hr a ha).1 h4.le
    have hb' := Int.ediv_nonneg (hr b hb).1 h4.le
    have hq : a / 4^k = b / 4^k := by unfold f at he; omega
    have hm := Int.emod_add_mul_ediv a (4^k)
    rw [hp a ha b hb, hq] at hm
    exact hm.symm.trans (Int.emod_add_mul_ediv b (4^k))
  have hs : S.image f ⊆ range 4 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hlt : a / 4^k < 4 := by
      apply Int.ediv_lt_of_lt_mul h4
      rw [← pow_succ' (4:ℤ) k]
      exact (hr a ha).2
    exact mem_range.mpr (by unfold f; omega)
  calc
    _ = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (range 4).card := card_le_card hs
    _ = _ := card_range _

private theorem carry_difference {D : ℤ} {c : ℕ → ℕ}
    {b m b' m' : ℕ → ℤ} {n : ℕ} (h : Chain D c b m n) (h' : Chain D c b' m' n) :
    ∃ z : ℤ, D*z = 4^n * (b n - b' n) - 3^(∑ i ∈ range n, c i) * (b 0 - b' 0) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (h.take (Nat.le_succ n)) (h'.take (Nat.le_succ n))
    refine ⟨3^(c n)*z + 4^n * (m n - m' n), ?_⟩
    rw [pow_succ (4:ℤ) n, sum_range_succ, pow_add]
    linear_combination (3:ℤ)^(c n) * hz - (4:ℤ)^n * (h n (by omega)) +
      (4:ℤ)^n * (h' n (by omega))

private theorem cancel_three {x : ℤ} {n q : ℕ} (h : (4:ℤ)^n ∣ 3^q*x) :
    (4:ℤ)^n ∣ x := by
  rw [four_eq] at h ⊢
  exact cancel_odd (odd_three q) h

private theorem carry_size {k s q : ℕ} {u v z : ℤ}
    (hz : (3:ℤ)^q*z = 4^(k+1)*v - 3^s*u)
    (hp : (4:ℤ)^k ∣ u) (hd : ¬ (4:ℤ)^(k+1) ∣ u) :
    (4:ℤ)^k ≤ |z| := by
  have hdiv : (4:ℤ)^k ∣ z := by
    apply cancel_three (q := q)
    rw [hz]
    exact dvd_sub ((pow_dvd_pow (4:ℤ) (Nat.le_succ k)).trans (dvd_mul_right _ _))
      (dvd_mul_of_dvd_right hp _)
  have hn : z ≠ 0 := by
    intro he
    apply hd
    apply cancel_three (q := s)
    have hEq : 3^s*u = (4:ℤ)^(k+1)*v := by
      rw [he, mul_zero] at hz
      exact (sub_eq_zero.mp hz.symm).symm
    rw [hEq]
    exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := hdiv
  have hw' : w ≠ 0 := by intro he; apply hn; rw [hw, he, mul_zero]
  have h₁ : (1:ℤ) ≤ |w| := by have := abs_pos.mpr hw'; omega
  rw [hw, abs_mul, abs_of_pos (by positivity : 0 < (4:ℤ)^k)]
  exact le_mul_of_one_le_right (by positivity) h₁

private theorem triangle (x y : ℤ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

theorem separate {r g k : ℕ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ}
    (hc : ∀ i < g, c i ≤ 2) (hk : k < g)
    (h : Chain (3^(r+1)) c b m g) (h' : Chain (3^(r+1)) c b' m' g)
    (ht : 40000 * 3^(2*g) * |b 0| ≤ (3:ℤ)^(r+1))
    (ht' : 40000 * 3^(2*g) * |b' 0| ≤ (3:ℤ)^(r+1))
    (hp : key k b = key k b') (hd : key (k+1) b ≠ key (k+1) b') :
    2498*(3:ℤ)^(r+1) ≤ 10000*|b (k+1) - b' (k+1)| := by
  let s := ∑ i ∈ range (k+1), c i
  have hs : s ≤ 2*g := by
    calc
      _ ≤ ∑ _i ∈ range (k+1), 2 :=
        sum_le_sum (fun i hi => hc i (by have := mem_range.mp hi; omega))
      _ = (k+1)*2 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := by omega
  let D := (3:ℤ)^(r+1)
  have hD : 0 < D := by unfold D; positivity
  have h₀ : (4:ℤ)^k ∣ b 0 - b' 0 :=
    Int.modEq_iff_dvd.mp (show b' 0 ≡ b 0 [ZMOD (4:ℤ)^k] from hp.symm)
  have h₁ : ¬ (4:ℤ)^(k+1) ∣ b 0 - b' 0 := by
    intro he
    have hm : b' 0 ≡ b 0 [ZMOD (4:ℤ)^(k+1)] := Int.modEq_iff_dvd.mpr he
    exact hd (show key (k+1) b' = key (k+1) b from hm).symm
  obtain ⟨z,hz⟩ := carry_difference (h.take (show k+1 ≤ g from hk))
    (h'.take (show k+1 ≤ g from hk))
  have hsize := carry_size (k := k) (s := s) hz h₀ h₁
  have hm : D * 4^k ≤ 4^(k+1) * |b (k+1) - b' (k+1)| + 3^(2*g) * (|b 0| + |b' 0|) := by
    calc
      _ ≤ D * |z| := mul_le_mul_of_nonneg_left hsize hD.le
      _ = |D*z| := by rw [abs_mul, abs_of_pos hD]
      _ = |4^(k+1)*(b (k+1)-b' (k+1)) - 3^s*(b 0-b' 0)| := congrArg abs hz
      _ ≤ |4^(k+1)*(b (k+1)-b' (k+1))| + |3^s*(b 0-b' 0)| := triangle _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4:ℤ)^(k+1)),
          abs_of_pos (by positivity : 0 < (3:ℤ)^s)]
        exact add_le_add le_rfl (mul_le_mul
          (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hs) (triangle _ _)
          (abs_nonneg _) (by positivity))
  have hdk : D ≤ D * 4^k := le_mul_of_one_le_right hD.le
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 4))
  rw [pow_succ (4:ℤ) k] at hm
  change 40000 * 3^(2*g) * |b 0| ≤ D at ht
  change 40000 * 3^(2*g) * |b' 0| ≤ D at ht'
  change 2498*D ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 4^k)
  linarith only [hm,ht,ht',hdk,hD]

end CollatzDeltaOne.Positive.TowardOne.Fan
