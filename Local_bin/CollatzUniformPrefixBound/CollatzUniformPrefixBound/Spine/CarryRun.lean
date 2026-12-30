import CollatzUniformPrefixBound.Spine.CarryOrder

/-! Local windows in the paired reverse word. A carry is a signed integer.
The denominator D is kept fixed. Taking a window means translating all three
functions c, b and m by the same index, with c the count in each pair. -/

namespace CollatzUniformPrefixBound.Carry
open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

def Chain (D : ℤ) (c : ℕ → ℕ) (b m : ℕ → ℤ) (g : ℕ) : Prop :=
  ∀ j < g, 4 * b (j+1) = 3^(c j) * b j + m j * D

def Centered (D : ℤ) (b : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ j ≤ n, 2 * |b j| ≤ D

def nz (m : ℕ → ℤ) (n : ℕ) := (range n).filter (fun j => m j ≠ 0)
def large (D : ℤ) (b : ℕ → ℤ) (n : ℕ) :=
  (range n).filter (fun j => D ≤ 14 * |b j|)

theorem Chain.take {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {n g : ℕ}
    (h : Chain D c b m n) (hg : g ≤ n) : Chain D c b m g :=
  fun i hi => h i (lt_of_lt_of_le hi hg)

theorem Chain.window {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {n u g : ℕ}
    (h : Chain D c b m n) (hg : u+g ≤ n) :
    Chain D (fun i => c (u+i)) (fun i => b (u+i)) (fun i => m (u+i)) g := by
  intro i hi
  simpa only [Nat.add_assoc] using h (u+i) (by omega)

theorem Centered.window {D : ℤ} {b : ℕ → ℤ} {n u g : ℕ}
    (h : Centered D b n) (hg : u+g ≤ n) :
    Centered D (fun i => b (u+i)) g :=
  fun i hi => h (u+i) (by omega)

/-- Subtracting the two recurrences removes every common carry.
This gives the needed congruence without forming modular inverses. -/
theorem difference {D : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ} {g : ℕ}
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (he : ∀ i < g, m i = m' i) :
    (4:ℤ)^g * (b g - b' g) = 3^(∑ j ∈ range g, c j) * (b 0 - b' 0) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have H := ih (h.take (Nat.le_succ g)) (h'.take (Nat.le_succ g))
      (fun i hi => he i (by omega))
    have step : 4 * (b (g+1) - b' (g+1)) = 3^(c g) * (b g - b' g) := by
      rw [mul_sub, h g (by omega), h' g (by omega), he g (by omega)]
      ring
    rw [pow_succ, mul_assoc, step, sum_range_succ, pow_add]
    linear_combination (3:ℤ)^(c g) * H

theorem start_congruence {D : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ} {g : ℕ}
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (he : ∀ i < g, m i = m' i) : (4:ℤ)^g ∣ b 0 - b' 0 := by
  rw [four_eq]
  apply cancel_odd (odd_three (∑ j ∈ range g, c j))
  rw [← difference h h' he, four_eq]
  exact dvd_mul_right _ _

/-- At the forced exit time, p,q are candidate increments A(t₀)−A(u).
The history through u fixes star and the next g pair counts fix c.
No condition has been imposed on how the intervening bits were sampled. -/
theorem unique_count {D star : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ}
    {g r p q : ℕ} (hr : 17 ≤ r) (hg : r ≤ 2^g) (hb : ¬ (4:ℤ) ∣ star)
    (hp : p ≤ 2*r) (hq : q ≤ 2*r)
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (hx : b 0 = star*3^p) (hx' : b' 0 = star*3^q)
    (he : ∀ i < g, m i = m' i) : p = q := by
  apply unique_exponent hr hg hb hp hq
  rw [← hx, ← hx']
  exact start_congruence h h' he

/-- Bound the carry directly, with no division by the denominator. -/
theorem carry_bound {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {n : ℕ}
    (hD : 0 < D) (hc : ∀ j < n, c j ≤ 2)
    (h : Chain D c b m n) (hb : Centered D b n) (j : ℕ) (hj : j < n) :
    |m j| ≤ 6 := by
  have hh : |m j| * D ≤ 4 * |b (j+1)| + 9 * |b j| := by
    have H : m j * D = 4 * b (j+1) - 3^(c j) * b j := by
      linear_combination -(h j hj)
    calc
      _ = |m j * D| := by rw [abs_mul, abs_of_pos hD]
      _ ≤ |4 * b (j+1)| + |(3:ℤ)^(c j) * b j| := by
        rw [H, sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (4*b (j+1)) (-((3:ℤ)^(c j)*b j))
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ) < 4),
          abs_of_pos (by positivity : 0 < (3:ℤ)^(c j))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by simpa only [show (3:ℤ)^2 = 9 by decide] using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (hc j hj))
          (abs_nonneg _))
  by_contra hm
  have h7 : 7 * D ≤ |m j| * D :=
    mul_le_mul_of_nonneg_right (by omega) hD.le
  have hb₀ := hb j (by omega)
  have hb₁ := hb (j+1) (by omega)
  omega

theorem small_zero {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {n : ℕ}
    (hD : 0 < D) (hc : ∀ j < n, c j ≤ 2) (h : Chain D c b m n)
    (j : ℕ) (hj : j < n) (hj₀ : 14 * |b j| < D) (hj₁ : 14 * |b (j+1)| < D) :
    m j = 0 := by
  have hq := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (hc j hj)
  have hlo := mul_le_mul_of_nonneg_left (neg_abs_le (b j))
    (by positivity : (0:ℤ) ≤ 3^(c j))
  have hhi := mul_le_mul_of_nonneg_left (le_abs_self (b j))
    (by positivity : (0:ℤ) ≤ 3^(c j))
  have hu := mul_le_mul_of_nonneg_right hq (abs_nonneg (b j))
  have he := h j hj
  have hl := neg_abs_le (b (j+1))
  have hr := le_abs_self (b (j+1))
  rcases lt_trichotomy (m j) 0 with hn | hz | hp
  · have := mul_le_mul_of_nonneg_right (show m j ≤ -1 by omega) hD.le
    nlinarith
  · exact hz
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ m j by omega) hD.le
    nlinarith

/-- A nonzero carry is covered by one of the two neighboring large
phases. The extra position n is outside the tested phase prefix. -/
theorem sparse_of_few_large {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {n : ℕ}
    (hD : 0 < D) (hc : ∀ j < n, c j ≤ 2) (h : Chain D c b m n) :
    (nz m n).card ≤ 2 * (large D b n).card + 1 := by
  let L := large D b n
  have hs : nz m n ⊆ L ∪ (insert n L).image (fun j => j-1) := by
    intro i hi
    obtain ⟨hi, hmi⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    by_cases h0 : D ≤ 14 * |b i|
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,h0⟩))
    apply mem_union.mpr
    right
    refine mem_image.mpr ⟨i+1, ?_, by omega⟩
    by_cases h1 : i+1 = n
    · exact mem_insert.mpr (Or.inl h1)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩))
    by_contra h2
    exact hmi (small_zero hD hc h i hi' (lt_of_not_ge h0) (lt_of_not_ge h2))
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_image_le (s := insert n L) (f := fun j : ℕ => j-1)
  have h3 := card_insert_le n L
  change (nz m n).card ≤ 2 * L.card + 1
  omega

/-- A carry-free initial window allows exact cancellation of 4^l. -/
theorem zero_run {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {l : ℕ}
    (h : Chain D c b m l) (hz : ∀ i < l, m i = 0) :
    (4:ℤ)^l ∣ b 0 ∧
    (4:ℤ)^l * b l = 3^(∑ i ∈ range l, c i) * b 0 := by
  have h0 : Chain D c (fun _ => 0) (fun _ => 0) l := by
    intro i hi
    simp
  exact ⟨by simpa using start_congruence h h0 hz, by simpa using difference h h0 hz⟩

theorem run_end {D star : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {l : ℕ}
    (h : Chain D c b m l) (hz : ∀ i < l, m i = 0)
    (hs : b 0 = 4^l * star) :
    b l = star * 3^(∑ i ∈ range l, c i) := by
  apply mul_left_cancel₀ (by positivity : (4:ℤ)^l ≠ 0)
  rw [(zero_run h hz).2, hs]
  ring

theorem run_length {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {l : ℕ}
    (h : Chain D c b m l) (hz : ∀ i < l, m i = 0)
    (hb : 2*|b 0| ≤ D) (hne : b 0 ≠ 0) : 2 * (4:ℤ)^l ≤ D := by
  obtain ⟨x,hx⟩ := (zero_run h hz).1
  have hx' : x ≠ 0 := by intro h0; rw [h0,mul_zero] at hx; exact hne hx
  have h1 : (1:ℤ) ≤ |x| := by have := abs_pos.mpr hx'; omega
  have he := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℤ) ≤ 4^l)
  rw [hx, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 4^l)] at hb
  linarith

/-- If the run ends while another factor 4 remains, a large binomial
increment is forced. The exact conclusion 4·4^l ≤ 9·3^(sum c)
expresses the logarithmic lower deviation without rounding constants. -/
theorem early_exit {D : ℤ} {c : ℕ → ℕ} {b m : ℕ → ℤ} {l : ℕ}
    (hD : 0 < D) (hodd : ∃ w : ℤ, D = 2*w+1) (hc : c l ≤ 2)
    (h : Chain D c b m (l+1)) (hb : Centered D b (l+1))
    (hz : ∀ i < l, m i = 0) (hn : m l ≠ 0)
    (hd : (4:ℤ)^(l+1) ∣ b 0) :
    4 ∣ m l ∧ 2*D ≤ 9*|b l| ∧ 4*(4:ℤ)^l ≤ 9*3^(∑ i ∈ range l, c i) := by
  have H := h.take (Nat.le_succ l)
  have hd' : (4:ℤ) ∣ b l := by
    obtain ⟨v,hv⟩ := hd
    rw [pow_succ, mul_assoc] at hv
    rw [run_end H hz hv]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hs := h l (by omega)
  have h4 : 4 ∣ m l := by
    apply cancel_odd (s := 2) hodd
    have hmul : D * m l = 4 * b (l+1) - 3^(c l) * b l := by nlinarith
    rw [hmul]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd' _)
  have hml : 4 ≤ |m l| := by
    have hma := le_abs_self (m l)
    have hmb := neg_abs_le (m l)
    omega
  have hp : (3:ℤ)^(c l) ≤ 9 := by
    simpa only [show (3:ℤ)^2 = 9 by decide] using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hc
  have hbig : 2*D ≤ 9*|b l| := by
    have h1 := mul_le_mul_of_nonneg_right hml hD.le
    have h2 := hb (l+1) le_rfl
    have h3 := mul_le_mul_of_nonneg_right hp (abs_nonneg (b l))
    have h4' := abs_add_le (4*b (l+1)) (-((3:ℤ)^(c l)*b l))
    rw [← sub_eq_add_neg, abs_neg] at h4'
    rw [show 4*b (l+1) - 3^(c l)*b l = m l*D by linarith,
      abs_mul, abs_of_pos hD, abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ) < 4),
      abs_of_pos (by positivity : 0 < (3:ℤ)^(c l))] at h4'
    nlinarith
  refine ⟨h4,hbig,?_⟩
  let a := ∑ i ∈ range l, c i
  have he := congrArg (fun x : ℤ => |x|) (zero_run H hz).2
  change |(4:ℤ)^l*b l| = |(3:ℤ)^a*b 0| at he
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4:ℤ)^l),
      abs_of_pos (by positivity : 0 < (3:ℤ)^a)] at he
  have hl := mul_le_mul_of_nonneg_left hbig (by positivity : (0:ℤ) ≤ 4^l)
  have hu := mul_le_mul_of_nonneg_left (hb 0 (by omega)) (by positivity : (0:ℤ) ≤ 3^a)
  apply le_of_mul_le_mul_right _ hD
  change 4*(4:ℤ)^l * D ≤ 9*(3:ℤ)^a * D
  nlinarith only [he,hl,hu]

end CollatzUniformPrefixBound.Carry
