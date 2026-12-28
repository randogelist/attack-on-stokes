import CollatzNaturalClock.Spine.Mass

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem shortcut_add_twice (x u : ℕ) :
    shortcut (x + 2*u) = shortcut x + 3^(x % 2)*u := by
  have hp : (x + 2*u) % 2 = x % 2 := by omega
  unfold shortcut
  rw [hp]
  by_cases he : x % 2 = 0
  · simp only [if_pos he]
    rw [he, pow_zero, one_mul]
    omega
  · have ho : x % 2 = 1 := by omega
    simp only [if_neg he]
    rw [ho, pow_one]
    omega

/-- Adding a multiple of the cylinder length preserves each prefix parity
    and translates its site by the exact linear part of the shortcut. -/
theorem lift_sites (z t l : ℕ) {i : ℕ} (hi : i ≤ l) :
    oddCount (z+2^l*t) i = oddCount z i ∧
    site (z+2^l*t) i = site z i + 2^(l-i) * (3^(oddCount z i) * t) := by
  induction i with
  | zero => simp [oddCount, site]
  | succ i ih =>
    obtain ⟨ho, hs⟩ := ih (by omega)
    let u := 2^(l-(i+1)) * (3^(oddCount z i) * t)
    have hs' : site (z+2^l*t) i = site z i + 2*u := by
      rw [hs, show l-i = l-(i+1)+1 by omega, pow_succ]
      unfold u
      ring
    constructor
    · change oddCount (z+2^l*t) i + site (z+2^l*t) i % 2 =
        oddCount z i + site z i % 2
      rw [ho, hs']
      omega
    · change shortcut (site (z+2^l*t) i) = shortcut (site z i) +
        2^(l-(i+1)) * (3^(oddCount z i + site z i % 2) * t)
      rw [hs', shortcut_add_twice, pow_add]
      unfold u
      ring

/-- At the final cut the tested congruence and the upper bound on the
    low representative give a nonnegative lift to the prescribed anchor. -/
theorem lift_exists {e B m d z : ℕ} (ht : test e B m d m z)
    (hz : site z (2*m) ≤ 2^e) :
    ∃ t : ℕ, site (z+2^(2*m)*t) (2*m) = 2^e := by
  let a := 3^(oddCount z (2*m))
  have hc : site z (2*m) % a = 2^e % a := by
    simpa only [a, tailOnes, Nat.sub_self, mul_zero, show oddCount z 0 = 0 by rfl,
      Nat.sub_zero] using ht.2.2.2
  let t := 2^e / a - site z (2*m) / a
  refine ⟨t, ?_⟩
  rw [(lift_sites z t (2*m) (i := 2*m) le_rfl).2, Nat.sub_self, pow_zero, one_mul]
  change site z (2*m) + a * (2^e / a - site z (2*m) / a) = 2^e
  rw [Nat.mul_sub_left_distrib]
  have h₁ := Nat.mod_add_div (site z (2*m)) a
  have h₂ := Nat.mod_add_div (2^e) a
  omega

end CollatzNaturalClock.BX106
