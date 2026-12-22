import URHConditional.main
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Arithmetic stability for the original signed Euclidean division. -/
set_option autoImplicit false
namespace URHConditional.S01Core

def digitQ (c : Code) (m r : ℕ) : ℚ := (c.digit m r : ℚ) / (m : ℚ)^4

def err (m : ℕ) : ℚ := 1 / (m : ℚ)^4

structure Controlled (c : Code) (D : ℕ) : Prop where
  positive : 1 ≤ D
  size : ∀ m r : ℕ, 2 ≤ r → r ≤ m →
    |digitQ c m r| ≤ (D : ℚ) * r + err m
  consistent : ∀ m n r : ℕ, 2 ≤ r → r ≤ m → m ≤ n →
    |digitQ c m r - digitQ c n r| ≤ err m + err n

private def partialQ (c : Code) (m i k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 2 k, digitQ c m r / (r : ℚ)^(6+i)

private def rawSample (c : Code) (m i : ℕ) : ℚ :=
  (c.bias : ℚ) * harmonic (6+i) + (c.pole : ℚ) / (5+(i : ℚ)) - partialQ c m i m

private theorem floor_gap (a b : ℤ) (hb : 0 < b) :
    0 ≤ (a : ℚ) / b - ((a / b : ℤ) : ℚ) ∧
    (a : ℚ) / b - ((a / b : ℤ) : ℚ) ≤ 1 := by
  have he : (↑(a % b) : ℚ) + (b : ℚ) * ↑(a / b) = (a : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv a b
  have h0 : (0 : ℚ) ≤ ↑(a % b) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have h1 : (↑(a % b) : ℚ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [sub_nonneg, le_div_iff₀ hb']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb']
    linarith

private theorem rounding (c : Code) (m i : ℕ) (hm : 2 ≤ m) :
    |sample c m i - rawSample c m i| ≤ 1 / (m : ℚ)^3 := by
  let A := (m : ℚ)^4 * c.bias * harmonic (6+i)
  let B := (m : ℚ)^4 * c.pole / (5+(i : ℚ))
  let t (r : ℕ) := (c.digit m r : ℚ) / (r : ℚ)^(6+i)
  let u (r : ℕ) := c.digit m r / (r : ℤ)^(6+i)
  let J := Finset.Icc 2 m
  have hq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have mp : (0 : ℚ) < m := by linarith
  have ht (r : ℕ) (hr : r ∈ J) : 0 ≤ t r - (u r : ℚ) ∧ t r - (u r : ℚ) ≤ 1 := by
    have hrp : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1
    have h := floor_gap (c.digit m r) ((r : ℤ)^(6+i)) (by positivity)
    push_cast at h
    exact h
  have htl : 0 ≤ ∑ r ∈ J, (t r - (u r : ℚ)) :=
    Finset.sum_nonneg fun r hr => (ht r hr).1
  have htu : (∑ r ∈ J, (t r - (u r : ℚ))) ≤ (m : ℚ) := by
    have hcard : J.card ≤ m := by
      dsimp [J]
      rw [Nat.card_Icc]
      omega
    calc
      _ ≤ ∑ _r ∈ J, (1 : ℚ) := Finset.sum_le_sum fun r hr => (ht r hr).2
      _ = (J.card : ℚ) := by simp
      _ ≤ (m : ℚ) := by exact_mod_cast hcard
  have e : sample c m i - rawSample c m i =
      ((⌊A⌋ : ℚ) - A + ((⌊B⌋ : ℚ) - B) +
        ∑ r ∈ J, (t r - (u r : ℚ))) / (m : ℚ)^4 := by
    have hpart : partialQ c m i m = (∑ r ∈ J, t r) / (m : ℚ)^4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [digitQ, t]
      ring
    rw [Finset.sum_sub_distrib]
    unfold sample word rawSample
    rw [hpart]
    push_cast
    dsimp only [J, u, A, B]
    field_simp
    <;> ring
  rw [e, abs_div, abs_of_pos (pow_pos mp 4)]
  have hh : 1 / (m : ℚ)^3 = (m : ℚ) / (m : ℚ)^4 := by field_simp
  rw [hh]
  apply div_le_div_of_nonneg_right _ (pow_pos mp 4).le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le A, Int.lt_floor_add_one A, Int.floor_le B,
    Int.lt_floor_add_one B]

private theorem common_error {c : Code} {D : ℕ} (h : Controlled c D)
    (m n i : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    |partialQ c m i m - partialQ c n i m| ≤ 1 / (8 * (m : ℚ)^3) := by
  have mp : 0 < m := by omega
  have mp' : (0 : ℚ) < m := by positivity
  have hmn' : (m : ℚ) ≤ n := by exact_mod_cast hmn
  have hpow : err n ≤ err m :=
    one_div_le_one_div_of_le (pow_pos mp' 4) (pow_le_pow_left₀ mp'.le hmn' 4)
  have hc : (Finset.Icc 2 m).card ≤ m := by rw [Nat.card_Icc]; omega
  unfold partialQ
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.Icc 2 m, |digitQ c m r / (r : ℚ)^(6+i) -
          digitQ c n r / (r : ℚ)^(6+i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.Icc 2 m, (2 * err m / 16) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_Icc.mp hr
      have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hr'.1
      have hx : (16 : ℚ) ≤ (r : ℚ)^(6+i) := by
        calc
          _ = (2 : ℚ)^4 := by norm_num
          _ ≤ (r : ℚ)^4 := pow_le_pow_left₀ (by norm_num) hrq 4
          _ ≤ (r : ℚ)^(6+i) := pow_le_pow_right₀ (by linarith) (by omega)
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℚ) < (r : ℚ)^(6+i) by linarith)]
      exact div_le_div₀ (by unfold err; positivity)
        (by linarith only [h.consistent m n r hr'.1 hr'.2 hmn, hpow]) (by norm_num) hx
    _ = ((Finset.Icc 2 m).card : ℚ) * (2 * err m / 16) := by simp
    _ ≤ (m : ℚ) * (2 * err m / 16) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold err; positivity)
    _ = _ := by unfold err; field_simp <;> ring

private theorem reciprocal_step (x : ℚ) (hx : 0 < x) :
    4 / (x+1)^5 ≤ 1 / x^4 - 1 / (x+1)^4 := by
  field_simp
  <;> nlinarith [show 0 ≤ x^2 by positivity, show 0 ≤ x^3 by positivity]

private theorem extra_term {c : Code} {D : ℕ} (h : Controlled c D)
    (n i k : ℕ) (hk : 1 ≤ k) (hkn : k+1 ≤ n) :
    |digitQ c n (k+1) / ((k : ℚ)+1)^(6+i)| ≤
      ((D : ℚ) / 2) * (1 / (k : ℚ)^4 - 1 / ((k : ℚ)+1)^4) := by
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℚ) < k := by linarith
  have hd : (1 : ℚ) ≤ D := by exact_mod_cast h.positive
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : err n ≤ 1 := by
    unfold err
    have hx : (1 : ℚ) ≤ (n : ℚ)^4 := one_le_pow₀ hn
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hx
  have hx : |digitQ c n (k+1)| ≤ 2 * D * ((k : ℚ)+1) := by
    have hh := h.size n (k+1) (by omega) hkn
    rw [Nat.cast_add, Nat.cast_one] at hh
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ D by positivity) hkp.le]
  have hp : (0 : ℚ) < (k : ℚ)+1 := by linarith
  rw [abs_div, abs_of_pos (pow_pos hp _)]
  calc
    _ ≤ 2 * D * ((k : ℚ)+1) / ((k : ℚ)+1)^6 :=
      div_le_div₀ (by positivity) hx (pow_pos hp 6) (pow_le_pow_right₀ (by linarith) (by omega))
    _ = ((D : ℚ) / 2) * (4 / ((k : ℚ)+1)^5) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_step _ hkp) (by positivity)

private theorem tail_bound {c : Code} {D : ℕ} (h : Controlled c D)
    (m n i : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    |partialQ c n i n - partialQ c n i m| ≤
      ((D : ℚ) / 2) * (1 / (m : ℚ)^4 - 1 / (n : ℚ)^4) := by
  have cum (k : ℕ) (hk : m ≤ k) (hkn : k ≤ n) :
      |partialQ c n i k - partialQ c n i m| ≤
        ((D : ℚ) / 2) * (1 / (m : ℚ)^4 - 1 / (k : ℚ)^4) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have he : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hh : partialQ c n i (k+1) =
          digitQ c n (k+1) / ((k : ℚ)+1)^(6+i) + partialQ c n i k := by
        unfold partialQ
        rw [he, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      rw [hh, add_sub_assoc, Nat.cast_add, Nat.cast_one]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (extra_term h n i k (by omega) hkn) (ih (by omega))).trans ?_
      exact le_of_eq (by ring)
  exact cum n hmn le_rfl

private theorem extra_error {c : Code} {D : ℕ} (h : Controlled c D)
    (m n i : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) (hd : D ≤ m) :
    |partialQ c n i n - partialQ c n i m| ≤ 1 / (2 * (m : ℚ)^3) := by
  have mp : 0 < m := by omega
  have mp' : (0 : ℚ) < m := by positivity
  calc
    _ ≤ ((D : ℚ) / 2) * (1 / (m : ℚ)^4 - 1 / (n : ℚ)^4) :=
      tail_bound h m n i (by omega) hmn
    _ ≤ ((D : ℚ)/2) * (1 / (m : ℚ)^4) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ ((m : ℚ)/2) * (1 / (m : ℚ)^4) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hd)
        (by norm_num)) (by positivity)
    _ = _ := by field_simp <;> ring

/-- All signed digit floors are included. No limit of the samples is assumed. -/
theorem stable_samples_twice {c : Code} {D : ℕ} (h : Controlled c D) (m n : ℕ)
    (hm : 2 ≤ m) (hd : D ≤ m) (hn : 2*m ≤ n) (i : Fin m) :
    |sample c m i.val - sample c n i.val| ≤ 2 / (m : ℚ)^3 := by
  have hmn : m ≤ n := by omega
  have mp : 0 < m := by omega
  have mp' : (0 : ℚ) < m := by positivity
  have hnq : 2 * (m : ℚ) ≤ n := by exact_mod_cast hn
  have hn3 : 1 / (n : ℚ)^3 ≤ 1 / (2 * (m : ℚ))^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hnq 3)
  have dec : sample c m i.val - sample c n i.val =
      (sample c m i.val - rawSample c m i.val) +
      (partialQ c n i.val n - partialQ c n i.val m) -
      (partialQ c m i.val m - partialQ c n i.val m) -
      (sample c n i.val - rawSample c n i.val) := by
    unfold rawSample
    ring
  have sub_bound (x y : ℚ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rw [dec]
  refine (sub_bound _ _).trans ?_
  refine (add_le_add ((sub_bound _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (rounding c m i.val hm)
      (extra_error h m n i.val hm hmn hd))) (common_error h m n i.val hm hmn)))
      ((rounding c n i.val (by omega)).trans hn3)).trans ?_
  field_simp
  <;> norm_num
  <;> linarith [pow_pos mp' 3]

theorem stable_samples {c : Code} {D : ℕ} (h : Controlled c D) (m n : ℕ)
    (hm : 2 ≤ m) (hd : D ≤ m) (hn : 4*m ≤ n) (i : Fin m) :
    |sample c m i.val - sample c n i.val| ≤ 2 / (m : ℚ)^3 :=
  stable_samples_twice h m n hm hd (by omega) i

/-- For every dimension, the original finite sample is strictly positive.
Only the coefficient bound and a bias at least D are needed. -/
theorem sample_pos {c : Code} {D : ℕ} (h : Controlled c D) (hb : D ≤ c.bias)
    (n i : ℕ) (hn : 2 ≤ n) : 0 < sample c n i := by
  have hp : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hd : (1 : ℚ) ≤ D := by exact_mod_cast h.positive
  have hb' : (D : ℚ) ≤ c.bias := by exact_mod_cast hb
  have ht := tail_bound h 1 n i le_rfl (by omega)
  have he : partialQ c n i 1 = 0 := by
    unfold partialQ
    rw [Finset.Icc_eq_empty (by decide : ¬ (2 : ℕ) ≤ 1), Finset.sum_empty]
  rw [he, sub_zero, Nat.cast_one, one_pow, div_one] at ht
  have hu : partialQ c n i n ≤ (D : ℚ) / 2 :=
    (le_abs_self _).trans (ht.trans
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))))
  have hh : (1 : ℚ) ≤ harmonic (6+i) := by
    have mem : (1 : ℕ) ∈ Finset.Icc 1 (6+i) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    simpa only [Nat.cast_one, div_one, harmonic] using
      (Finset.single_le_sum (f := fun r : ℕ => 1 / (r : ℚ)) (fun _ _ => by positivity) mem)
  have hbase : (D : ℚ) ≤ (c.bias : ℚ) * harmonic (6+i) :=
    hb'.trans (le_mul_of_one_le_right (by positivity) hh)
  have hpole : 0 ≤ (c.pole : ℚ) / (5+(i : ℚ)) := by positivity
  have hr := (abs_le.mp (rounding c n i hn)).1
  have hc : 1 / (n : ℚ)^3 ≤ 1 / (2 : ℚ)^3 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 3)
  unfold rawSample at hr
  linarith only [hu, hbase, hpole, hr, hc, hd]

theorem grid_pos {c : Code} {D : ℕ} (h : Controlled c D) (hb : D ≤ c.bias)
    (n i j : ℕ) (hn : 2 ≤ n) : 0 < grid c n i j := by
  unfold grid
  refine add_pos_of_pos_of_nonneg
    (div_pos (add_pos (sample_pos h hb n i hn) (sample_pos h hb n j hn)) (by positivity)) ?_
  split <;> positivity

end URHConditional.S01Core

#print axioms URHConditional.S01Core.stable_samples

#print axioms URHConditional.S01Core.grid_pos
