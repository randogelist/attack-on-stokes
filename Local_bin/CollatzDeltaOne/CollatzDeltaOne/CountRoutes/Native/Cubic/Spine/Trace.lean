import CollatzDeltaOne.PrimeTransfer.Prices.Lifts

/-! An ordered list of odd positions, represented by its weighted sum.
The highest position is removed first when constructing the inverse orbit. -/
namespace CollatzDeltaOne.CountRoutes.Native.Cubic
open CollatzDeltaOne.Positive.Shortcut
open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

inductive Trace : ℕ → ℕ → ℕ → Prop where
  | nil (n : ℕ) : Trace n 0 0
  | cons {a n r S : ℕ} (h : a < n) (p : Trace a r S) :
      Trace n (r+1) (2^a+3*S)

namespace Trace

theorem shift {n r S : ℕ} (t : Trace n r S) (b : ℕ) :
    Trace (n+b) r (2^b*S) := by
  induction t with
  | nil n =>
    rw [Nat.mul_zero]
    exact Trace.nil _
  | @cons a n r S h _ ih =>
    rw [show 2^b*(2^a+3*S) = 2^(a+b)+3*(2^b*S) by rw [pow_add]; ring]
    exact Trace.cons (by omega) ih

theorem extend {n r S k : ℕ} (t : Trace n r S) (hk : n ≤ k) :
    Trace k r S := by
  cases t with
  | nil => exact Trace.nil k
  | cons h p => exact Trace.cons (h.trans_le hk) p

private theorem cancel_twos {a p S : ℕ}
    (h : p*2^a ≡ 2^a+3*S [MOD 3]) : p ≡ 1 [MOD 3] := by
  have hc : Nat.Coprime 3 (2^a) := (show Nat.Coprime 3 2 by decide).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
  rw [Nat.mul_comm (2^a) p, Nat.mul_one]
  refine h.trans ?_
  rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl

/-- Realize a trace at any terminal value satisfying the divisibility test. -/
theorem realize_exact {n r S v : ℕ} (t : Trace n r S)
    (h : v*2^n ≡ S [MOD 3^r]) :
    ∃ z : ℕ, v*2^n = S+3^r*z ∧ orbit n z = v := by
  induction t generalizing v with
  | nil n =>
    exact ⟨v*2^n, by simp, halve v n⟩
  | @cons a n r S ha _ ih =>
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = k+1+a := ⟨n-(a+1), by omega⟩
    have he : v*2^n = v*2^k*2*2^a := by
      rw [hk, pow_add (2:ℕ) (k+1) a, pow_succ (2:ℕ) k]
      ring
    rw [he, pow_succ' (3:ℕ) r] at h
    have hm := cancel_twos (h.of_dvd (dvd_mul_right 3 (3^r)))
    change v*2^k*2 % 3 = 1 % 3 at hm
    obtain ⟨u,hu⟩ : ∃ u : ℕ, 3*u+1 = v*2^k*2 :=
      ⟨(v*2^k*2)/3, by omega⟩
    have hH : H u = v*2^k := by rw [H]; split <;> omega
    have hc : u*2^a ≡ S [MOD 3^r] := by
      rw [← hu, show (3*u+1)*2^a = 3*(u*2^a)+2^a by ring,
        Nat.add_comm (2^a) (3*S)] at h
      exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
        (Nat.ModEq.add_right_cancel' (2^a) h)
    obtain ⟨z,hz,ho⟩ : ∃ z : ℕ, u*2^a = S+3^r*z ∧ orbit a z = u := by
      apply ih
      exact hc
    refine ⟨z, ?_, ?_⟩
    · calc
        v*2^n = (3*u+1)*2^a := by rw [he, hu]
        _ = 2^a+3*(u*2^a) := by ring
        _ = 2^a+3*S+3^(r+1)*z := by rw [hz, pow_succ (3:ℕ) r]; ring
    · rw [hk, orbit_add, ho, orbit_succ_first, hH, halve]

theorem realize {n r S y R : ℕ} (t : Trace n r S)
    (h : 4*2^n ≡ S+3^r*y [MOD 3^(r+R)]) :
    ∃ z : ℕ, z ≡ y [MOD 3^R] ∧ orbit n z = 4 := by
  rw [pow_add (3:ℕ) r R] at h
  have hs : 4*2^n ≡ S [MOD 3^r] := by
    refine (h.of_dvd (dvd_mul_right (3^r) (3^R))).trans ?_
    rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  obtain ⟨z,hz,ho⟩ := t.realize_exact hs
  rw [hz, Nat.add_comm S (3^r*z), Nat.add_comm S (3^r*y)] at h
  exact ⟨z, Nat.ModEq.mul_left_cancel' (pow_ne_zero r (by decide : (3:ℕ) ≠ 0))
    (Nat.ModEq.add_right_cancel' S h), ho⟩

end Trace
end CollatzDeltaOne.CountRoutes.Native.Cubic
