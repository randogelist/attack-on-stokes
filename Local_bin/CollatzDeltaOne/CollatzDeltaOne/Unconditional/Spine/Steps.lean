import CollatzDeltaOne.Spine.Cut

/-! Elementary inverse steps, with no schedule count or density limit. -/
namespace CollatzDeltaOne.Unconditional
open CollatzAP (H orbit orbit_succ orbit_succ_first orbit_add)
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Only the two units 1 and 2 can occur modulo 3. -/
theorem other_unit {a : ℕ} (h : a % 3 ≠ 0) (h₁ : a % 3 ≠ 1) :
    a % 3 = 2 := by
  have hp : 1 ≤ a % 3 := Nat.pos_of_ne_zero h
  have hl : 1 < a % 3 := lt_of_le_of_ne hp (Ne.symm h₁)
  have hu : a % 3 < 3 := Nat.mod_lt a (by decide)
  exact le_antisymm (Nat.le_of_lt_succ hu) (Nat.succ_le_of_lt hl)

theorem unit_positive {a : ℕ} (ha : a % 3 ≠ 0) : 0 < a :=
  Nat.pos_of_ne_zero fun h => ha (by rw [h, Nat.zero_mod])

theorem even_run (a n : ℕ) :
    orbit a (2^a * n) = n ∧ Inverse.odds a (2^a * n) = 0 := by
  induction a generalizing n with
  | zero => simp [Inverse.odds]
  | succ a ih =>
    rw [pow_succ (2:ℕ) a, mul_assoc (2^a) 2 n]
    obtain ⟨he,ho⟩ := ih (2*n)
    have hn : (2*n) % 2 = 0 := Nat.mul_mod_right 2 n
    constructor
    · rw [orbit_succ, he, H, if_pos hn, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
    · rw [Inverse.odds, he, ho, hn]

private theorem odd_from_balance {v z : ℕ} (he : 2*v = 1 + 3*z) :
    z % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · have h := congrArg (fun n : ℕ => n % 2) he
    change (2*v) % 2 = (1 + 3*z) % 2 at h
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod 3 z, hz, mul_zero] at h
    exact absurd h (by decide)
  · exact hz

theorem odd_window {d r y : ℕ} (hr : r < d) (hy : 0 < y)
    (hm : 2^d * y ≡ 2^r [MOD 3]) :
    ∃ z : ℕ, z % 2 = 1 ∧ 2^d * y = 2^r + 3 * (2^r*z) ∧
      orbit d (2^r*z) = y ∧ Inverse.odds d (2^r*z) = 1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hr)
  rw [Nat.succ_add, ← Nat.add_succ] at hk
  subst d
  let v := 2^k * y
  have hp : 2^(r+(k+1)) * y = 2^r * (2*v) := by
    unfold v
    rw [pow_add, pow_succ' (2:ℕ) k, mul_assoc (2^r), mul_assoc 2]
  rw [hp] at hm
  have hc : Nat.Coprime 3 (2^r) := (show Nat.Coprime 3 2 by decide).pow_right _
  have hx : 2*v ≡ 1 [MOD 3] :=
    Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (show 2^r * (2*v) ≡ 2^r * 1 [MOD 3] by simpa only [mul_one] using hm)
  change (2*v) % 3 = 1 at hx
  let z := (2*v)/3
  have he : 2*v = 1 + 3*z := by
    simpa only [hx] using (Nat.mod_add_div (2*v) 3).symm
  have hz := odd_from_balance he
  have hH : H z = v := by
    rw [H, hz, if_neg (by decide : (1:ℕ) ≠ 0), Nat.add_comm (3*z) 1, ← he,
      Nat.mul_div_cancel_left v (by decide : 0 < 2)]
  obtain ⟨ha,hb⟩ := even_run r z
  obtain ⟨ha',hb'⟩ := even_run k y
  refine ⟨z,hz,?_,?_,?_⟩
  · rw [hp, he, mul_add, mul_one, mul_left_comm (2^r) 3 z]
  · rw [Nat.add_comm r, orbit_add, ha, orbit_succ_first, hH]
    exact ha'
  · have h1 : Inverse.odds 1 z = 1 := by
      change 0 + z%2 = 1
      rw [zero_add, hz]
    have h2 : orbit 1 z = v := hH
    have h3 : Inverse.odds k v = 0 := hb'
    rw [Nat.add_comm r, Inverse.odds_cut, ha, hb, add_zero,
      Inverse.odds_cut k 1, h2, h1, h3]

/-- Take the next digit before expanding any of the powers in a schedule. -/
theorem mod_three_of_balance {x y a b : ℕ} (h : x + 3*a = y + 3*b) :
    x ≡ y [MOD 3] := by
  change x%3 = y%3
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun k : ℕ => k % 3) h

theorem cancel_three_of_balance {x y a b : ℕ} (h : x + 3*y + 3*a = x + 3*b) :
    y + a = b := by
  rw [add_assoc, ← mul_add] at h
  exact Nat.mul_left_cancel (by decide : 0 < 3) (Nat.add_left_cancel h)

theorem balance {x y m : ℕ} (h : x%m = y%m) :
    ∃ a b : ℕ, x + m*a = y + m*b := by
  refine ⟨y/m,x/m,?_⟩
  calc
    _ = x%m + m*(x/m) + m*(y/m) := by rw [Nat.mod_add_div]
    _ = y%m + m*(y/m) + m*(x/m) := by rw [h, add_right_comm]
    _ = _ := by rw [Nat.mod_add_div]

/-- Separate the scale of the translation from the desired modulus. -/
theorem scale_balance {x y s d i : ℕ} (h : x ≡ y + s*i [MOD s*d]) :
    ∃ a b : ℕ, x + s*(d*a) = y + s*(i + d*b) := by
  obtain ⟨a,b,he⟩ := balance (x := x) (y := y + s*i) (m := s*d) h
  refine ⟨a,b,?_⟩
  rw [mul_add s i, ← add_assoc y, ← mul_assoc s d a, ← mul_assoc s d b]
  exact he

theorem mod_of_balance {n d a b : ℕ} (i : Fin d)
    (h : n + d*a = i.val + d*b) : n % d = i.val := by
  have hh := congrArg (fun k : ℕ => k % d) h
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] using hh

private theorem choose_digit (a : ℕ) (h : a % 3 ≠ 0) :
    ∃ r : ℕ, r < 4 ∧ a ≡ 2^r [MOD 3] ∧ a % 9 ≠ 2^r % 9 := by
  by_cases hu : a % 3 = 1
  · by_cases hv : a % 9 = 1
    · exact ⟨2, by decide, show a % 3 = 1 from hu, by rw [hv]; decide⟩
    · exact ⟨0, by decide, show a % 3 = 1 from hu, hv⟩
  · have hh : a % 3 = 2 := other_unit h hu
    by_cases hv : a % 9 = 2
    · exact ⟨3, by decide, show a % 3 = 2 from hh, by rw [hv]; decide⟩
    · exact ⟨1, by decide, show a % 3 = 2 from hh, hv⟩

theorem unit_block {y : ℕ} (hy : y % 3 ≠ 0) :
    ∃ n : ℕ, orbit 4 n = y ∧ Inverse.odds 4 n = 1 ∧ n % 3 ≠ 0 := by
  have hp : 0 < y := unit_positive hy
  have h : (2^4 * y) % 3 ≠ 0 := by
    rw [Nat.mul_mod, show (2:ℕ)^4 % 3 = 1 by decide, one_mul, Nat.mod_mod]
    exact hy
  obtain ⟨r, hr, hm, hn⟩ := choose_digit (2^4 * y) h
  obtain ⟨z, _, he, ho, hc⟩ := odd_window (d := 4) (r := r) hr hp hm
  refine ⟨2^r*z, ho, hc, ?_⟩
  intro hz
  apply hn
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
  rw [he, hk, ← mul_assoc 3 3 k, show (3:ℕ)*3 = 9 by decide,
    Nat.add_mul_mod_self_left]

theorem unit_prefix (m : ℕ) :
    ∃ y : ℕ, orbit (4*m) y = 4 ∧ Inverse.odds (4*m) y = m ∧ y % 3 ≠ 0 := by
  induction m with
  | zero => exact ⟨4, rfl, rfl, by decide⟩
  | succ m ih =>
    obtain ⟨y, hy, hc, hu⟩ := ih
    obtain ⟨n, hn, h1, h3⟩ := unit_block hu
    refine ⟨n, ?_, ?_, h3⟩
    · rw [Nat.mul_succ, orbit_add, hn, hy]
    · rw [Nat.mul_succ, Inverse.odds_cut, hn, hc, h1]

def budget (q a : ℕ) := q * (a + 1)

-- Keep ternary widths symbolic at the large fixed exponents.
def widthAt (a : ℕ) : ℕ := 3^a

theorem budget_power (q a o : ℕ) (h : budget q a ≤ o) :
    (2 * 3^a)^q ≤ (3:ℕ)^o := by
  calc
    _ ≤ (3^(a+1))^q := Nat.pow_le_pow_left
      (by rw [pow_succ' (3:ℕ) a]; exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) q
    _ = 3^(budget q a) := by rw [← pow_mul, budget, Nat.mul_comm q]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

/-- The entries are the numbers of remaining steps immediately after
successive inverse odd moves, so they decrease strictly. -/
def slots : ℕ → List ℕ → Prop
  | _, [] => True
  | t, r :: rs => r < t ∧ slots r rs

def translation : List ℕ → ℕ
  | [] => 0
  | r :: rs => 2^r + 3 * translation rs

def Hits (t d y : ℕ) (i : Fin d) : Prop :=
  ∃ rs : List ℕ, slots t rs ∧
    2^t * y ≡ translation rs + 3^rs.length * i.val [MOD 3^rs.length * d]

end CollatzDeltaOne.Unconditional
