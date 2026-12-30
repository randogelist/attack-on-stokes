import CollatzDeltaOne.ShortRank.Spine.Step

namespace CollatzDeltaOne.ShortRank

open CollatzAP

set_option autoImplicit false

def F (l : ℕ) {k : ℕ} (v : Fin k → Fin l) : ℕ :=
  ∑ j : Fin k, 3^j.val * 4^(l * (k - 1 - j.val) + (v j).val)

theorem F_succ {l k : ℕ} (v : Fin (k+1) → Fin l) :
    F l v = 4^(l*k + (v 0).val) + 3 * F l (fun j : Fin k => v j.succ) := by
  unfold F
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ Nat.add ?_ ?_
  · simp
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hv : j.succ.val = j.val + 1 := rfl
    have hx : k + 1 - 1 - j.succ.val = k - 1 - j.val := by omega
    rw [hx, hv, pow_succ' (3 : ℕ) j.val, mul_assoc]

private theorem four_mod_three (n : ℕ) : 4^n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih] <;> norm_num

private theorem strip_multiple (a m t : ℕ) : (a + m*t) % m = a % m := by
  have h : m*t % m = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
  rw [Nat.add_mod, h, Nat.add_zero, Nat.mod_mod]

private theorem remove_digit {a c b m : ℕ} (h : a ≡ c + 3*b [MOD 3*m]) :
    a % 3 = c % 3 ∧ ∀ d : ℕ, a = c + 3*d → d ≡ b [MOD m] := by
  let p := (c + 3*b) / (3*m)
  let q := a / (3*m)
  have ha : a % (3*m) + (3*m)*q = a := Nat.mod_add_div _ _
  have hc : (c + 3*b) % (3*m) + (3*m)*p = c + 3*b := Nat.mod_add_div _ _
  change a % (3*m) = (c + 3*b) % (3*m) at h
  have he : a + (3*m)*p = (c + 3*b) + (3*m)*q := by omega
  have he' : a + 3*(m*p) = c + 3*(b + m*q) := by
    rw [← mul_assoc 3 m p, he]
    ring
  constructor
  · have h₃ := congrArg (fun n : ℕ => n % 3) he'
    simpa only [strip_multiple] using h₃
  · intro d hd
    rw [hd] at he'
    have hq : d + m*p = b + m*q := by omega
    change d % m = b % m
    simpa only [strip_multiple] using congrArg (fun n : ℕ => n % m) hq

theorem path {l k r y w : ℕ} (v : Fin k → Fin l)
    (h : 4^(l*k)*y ≡ F l v + 3^k*w [MOD 3^(k+r)]) :
    ∃ z : ℕ, orbit (2*l*k) z = y ∧ z ≡ w [MOD 3^r] := by
  induction k generalizing y with
  | zero =>
    refine ⟨y, ?_, ?_⟩
    · simp [orbit_zero]
    · simpa [F] using h
  | succ k ih =>
    have hm : (3 : ℕ)^(k+1+r) = 3 * 3^(k+r) := by
      rw [show k+1+r = k+r+1 by omega, pow_succ']
    have hb : F l v + 3^(k+1)*w =
        4^(l*k + (v 0).val) + 3*(F l (fun j : Fin k => v j.succ) + 3^k*w) := by
      rw [F_succ, pow_succ' (3 : ℕ) k]
      ring
    rw [hm, hb] at h
    obtain ⟨h₃, htail⟩ := remove_digit h
    have hy : y % 3 = 1 := by
      rw [Nat.mul_mod, four_mod_three, one_mul, Nat.mod_mod, four_mod_three] at h₃
      exact h₃
    obtain ⟨u, hu, he⟩ := step (v 0).isLt hy
    have hs : 4^(l*(k+1))*y = 4^(l*k + (v 0).val) + 3*(4^(l*k)*u) := by
      rw [Nat.mul_succ, pow_add, mul_assoc, ← he, pow_add]
      ring
    obtain ⟨z, hz, hzw⟩ :=
      ih (y := u) (fun j : Fin k => v j.succ) (htail _ hs)
    refine ⟨z, ?_, hzw⟩
    rw [show 2*l*(k+1) = 2*l + 2*l*k by ring, orbit_add, hz, hu]

end CollatzDeltaOne.ShortRank
