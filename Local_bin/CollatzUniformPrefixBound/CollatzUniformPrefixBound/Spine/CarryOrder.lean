import Mathlib

/-! Appendix A, BXM.2. Exact period in the dyadic modulus, using integer
divisibility throughout. The extra factor two in the starting coefficient
is allowed and costs precisely one binary digit of modulus. -/

namespace CollatzUniformPrefixBound.Carry

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Cancel an odd integer from a dyadic divisibility assertion. -/
theorem cancel_odd {b x : ℤ} (hb : ∃ w : ℤ, b = 2*w+1)
    {s : ℕ} (h : (2:ℤ)^s ∣ b*x) : (2:ℤ)^s ∣ x := by
  obtain ⟨w, rfl⟩ := hb
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    obtain ⟨y, hy⟩ := h
    rw [pow_succ] at hy
    let z := (2:ℤ)^s * y - w*x
    have hz : x = 2*z := by unfold z; nlinarith only [hy]
    have h' : (2:ℤ)^s ∣ (2*w+1)*z := by
      refine ⟨y, ?_⟩
      rw [hz] at hy
      nlinarith only [hy]
    obtain ⟨v,hv⟩ := ih h'
    exact ⟨v, by rw [hz, hv, pow_succ]; ring⟩

theorem odd_three (q : ℕ) : ∃ w : ℤ, (3:ℤ)^q = 2*w+1 := by
  induction q with
  | zero => exact ⟨0, by norm_num⟩
  | succ q ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨3*v+1, by rw [pow_succ, hv]; ring⟩

/-- Squaring 3^(2^(n+1)) increases the exact binary valuation by one. -/
theorem square_lift (n : ℕ) :
    ∃ w : ℤ, (3:ℤ)^(2^(n+1) : ℕ) = 1 + 2^(n+3)*(2*w+1) := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w + 2^(n+1) * (2*w+1)^2, ?_⟩
    rw [show n.succ + 1 = (n+1)+1 by omega, pow_succ (2:ℕ) (n+1),
        pow_mul, hw, show n.succ + 3 = (n+3)+1 by omega]
    simp only [pow_succ]
    ring

private theorem powers_one {a d : ℤ} (h : d ∣ a-1) (k : ℕ) :
    d ∣ a^k-1 := by
  obtain ⟨v,hv⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w*a+v, ?_⟩
    rw [pow_succ]
    linear_combination a * hw + hv

private theorem even_exponent {a : ℤ} {s k : ℕ} (hs : 1 ≤ s)
    (ha : ∃ w : ℤ, a = 1 + 2^s*(2*w+1))
    (h : (2:ℤ)^(s+1) ∣ a^k-1) : 2 ∣ k := by
  obtain ⟨w,hw⟩ := ha
  have he : (2:ℤ)^(s+1) ∣ a^2-1 := by
    refine ⟨(2*w+1) + 2^(s-1)*(2*w+1)^2, ?_⟩
    rw [pow_succ (2:ℤ) s, hw, show (2:ℤ)^s = 2^(s-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel hs]]
    ring
  by_contra hk
  have hodd : k = 2 * (k/2) + 1 := by omega
  obtain ⟨u,hu⟩ := powers_one he (k/2)
  obtain ⟨v,hv⟩ := h
  rw [hodd, pow_succ, pow_mul] at hv
  have h1 : (2:ℤ)^s*(2*w+1) = 2^s*(2*(v-u*a)) := by
    rw [pow_succ] at hu hv
    linear_combination hv - a * hu - hw
  have h2 := mul_left_cancel₀ (by positivity : (2:ℤ)^s ≠ 0) h1
  omega

/-- Characterization of all periods of 3 modulo 2^(n+3). -/
theorem order_two (n q : ℕ) :
    (2:ℤ)^(n+3) ∣ 3^q-1 ↔ (2:ℕ)^(n+1) ∣ q := by
  constructor
  · induction n generalizing q with
    | zero =>
      intro h
      have hh : (2:ℤ)^(1+1) ∣ 3^q-1 := dvd_trans (by norm_num) h
      simpa using even_exponent (a := 3) (by decide : 1 ≤ (1:ℕ))
        ⟨0, by norm_num⟩ hh
    | succ n ih =>
      intro h
      rw [show n.succ + 3 = n+3+1 by omega] at h
      obtain ⟨k,hk⟩ := ih q (dvd_trans (pow_dvd_pow _ (by omega : n+3 ≤ n+3+1)) h)
      rw [hk, pow_mul] at h
      obtain ⟨l,hl⟩ := even_exponent (by omega : 1 ≤ n+3) (square_lift n) h
      exact ⟨l, by rw [hk, hl, show n.succ+1 = n+1+1 by omega,
        pow_succ (2:ℕ) (n+1), mul_assoc]⟩
  · rintro ⟨k,rfl⟩
    rw [pow_mul]
    apply powers_one
    obtain ⟨w,hw⟩ := square_lift n
    exact ⟨2*w+1, by rw [hw]; ring⟩

theorem four_eq (g : ℕ) : (4:ℤ)^g = 2^(2*g) := by
  rw [pow_mul]
  norm_num

theorem order_four (g q : ℕ) (hg : 2 ≤ g) :
    (4:ℤ)^g ∣ 3^q-1 ↔ (2:ℕ)^(2*g-2) ∣ q := by
  rw [four_eq]
  have h := order_two (2*g-3) q
  rwa [show 2*g-3+3 = 2*g by omega, show 2*g-3+1 = 2*g-2 by omega] at h

/-- Dividing out a coefficient of valuation zero or one never costs
more than one power of two. -/
theorem cancel_star {b x : ℤ} {s : ℕ} (hb : ¬ (4:ℤ) ∣ b)
    (h : (2:ℤ)^(s+1) ∣ b*x) : (2:ℤ)^s ∣ x := by
  by_cases he : 2 ∣ b
  · obtain ⟨v,hv⟩ := he
    have hv' : ∃ w : ℤ, v = 2*w+1 := ⟨v/2, by omega⟩
    apply cancel_odd hv'
    obtain ⟨z,hz⟩ := h
    rw [hv, pow_succ] at hz
    exact ⟨z, by nlinarith only [hz]⟩
  · exact cancel_odd (show ∃ w : ℤ, b = 2*w+1 from ⟨b/2, by omega⟩)
      (dvd_trans (pow_dvd_pow _ (Nat.le_succ s)) h)

/-- The paper takes g = ceil(log₂ r). Only the inequality r ≤ 2^g is used. -/
theorem period_large {g r : ℕ} (hr : 17 ≤ r) (hg : r ≤ 2^g) :
    2 ≤ g ∧ 2*r < (2:ℕ)^(2*g-3) := by
  have hg' : 2 ≤ g := by
    by_contra h
    have h' := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show g ≤ 1 by omega)
    norm_num at h'
    omega
  have hp : (2:ℕ)^(2*g-3) * 8 = (2^g)^2 := by
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add, ← pow_mul,
      show 2*g-3+3 = g*2 by omega]
  exact ⟨hg', by nlinarith [Nat.mul_le_mul hg hg]⟩

private theorem unique_le {g r p q : ℕ} {b : ℤ} (hr : 17 ≤ r) (hg : r ≤ 2^g)
    (hb : ¬ (4:ℤ) ∣ b) (hp : p ≤ 2*r) (hle : q ≤ p)
    (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : p = q := by
  have he : b*3^p - b*3^q = 3^q * (b*(3^(p-q)-1)) := by
    have heq : (3:ℤ)^p = 3^q * 3^(p-q) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [heq]
    ring
  obtain ⟨hg', hper⟩ := period_large hr hg
  rw [he, four_eq] at h
  have ht := cancel_odd (odd_three q) h
  rw [show 2*g = (2*g-1)+1 by omega] at ht
  have ht' := cancel_star hb ht
  have horder := order_two (2*g-4) (p-q)
  rw [show 2*g-4+3 = 2*g-1 by omega, show 2*g-4+1 = 2*g-3 by omega] at horder
  have hdiv := horder.mp ht'
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < p-q) hdiv
  omega

theorem unique_exponent {g r p q : ℕ} {b : ℤ} (hr : 17 ≤ r) (hg : r ≤ 2^g)
    (hb : ¬ (4:ℤ) ∣ b) (hp : p ≤ 2*r) (hq : q ≤ 2*r)
    (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : p = q := by
  rcases le_total q p with hle | hle
  · exact unique_le hr hg hb hp hle h
  · exact (unique_le hr hg hb hq hle (by
      rw [← neg_sub]
      exact dvd_neg.mpr h)).symm

end CollatzUniformPrefixBound.Carry
