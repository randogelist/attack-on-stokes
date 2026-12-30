import CollatzDeltaOne.Spine.Cut

/-!
A finite affine certificate for a residue in an inverse layer.
The first inverse letter is prepended to the existing word.
No upper bound on the offset has to be proved by the caller.
-/
namespace CollatzDeltaOne.ShortCut
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Length, odd inverse count, and affine offset, before testing legality. -/
inductive PossibleOffset : ℕ → ℕ → ℕ → Prop
  | nil : PossibleOffset 0 0 0
  | even {d h z : ℕ} (p : PossibleOffset d h z) :
      PossibleOffset (d+1) h z
  | odd {d h z : ℕ} (p : PossibleOffset d h z) :
      PossibleOffset (d+1) (h+1) (2^d + 3*z)

/-- Concatenate inverse words in chronological order. -/
theorem PossibleOffset.append {d h z t k v : ℕ}
    (p : PossibleOffset d h z) (q : PossibleOffset t k v) :
    PossibleOffset (d+t) (h+k) (2^t * z + 3^h * v) := by
  induction p with
  | nil => simpa using q
  | @even d h z _ ih =>
    rw [show d+1+t = (d+t)+1 by omega]
    exact PossibleOffset.even ih
  | @odd d h z _ ih =>
    rw [show d+1+t = (d+t)+1 by omega, show h+1+k = (h+k)+1 by omega,
      show 2^t * (2^d + 3*z) + 3^(h+1) * v =
        2^(d+t) + 3*(2^t * z + 3^h * v) by
        rw [pow_add (2 : ℕ) d t, pow_succ (3 : ℕ) h]
        ring]
    exact PossibleOffset.odd ih

theorem PossibleOffset.zeros (d : ℕ) : PossibleOffset d 0 0 := by
  induction d with
  | zero => exact PossibleOffset.nil
  | succ _ ih => exact PossibleOffset.even ih

/-- A single odd step with exactly e positions after it. -/
theorem PossibleOffset.single {d e : ℕ} (he : e < d) :
    PossibleOffset d 1 (2^e) := by
  have p := (PossibleOffset.zeros (d - (e+1))).append
    (PossibleOffset.odd (PossibleOffset.zeros e))
  rw [show d - (e+1) + (e+1) = d by omega] at p
  simpa using p

def reachableViaAffine (d m i : ℕ) : Prop :=
  ∃ h z : ℕ, PossibleOffset d h z ∧ z + 3^h * i ≡ 2^d * 4 [MOD 3^h * m]

/-- At each step peel off a legal inverse. The two multiples permit
    a congruence with either sign, even when i is above the endpoint. -/
private theorem realize {d h z : ℕ} (p : PossibleOffset d h z) (m i c e : ℕ) :
    ∀ a : ℕ, 0 < a →
    2^d * a + 3^h * m * c = z + 3^h * i + 3^h * m * e →
    ∃ y : ℕ, 0 < y ∧ orbit d y = a ∧ Inverse.odds d y = h ∧
      y % m = i % m ∧ 2^d * a = 3^h * y + z := by
  induction p with
  | nil =>
    intro a ha he
    have eq : a + m*c = i + m*e := by simpa using he
    have ht := congrArg (fun n : ℕ => n % m) eq
    change (a + m*c) % m = (i + m*e) % m at ht
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at ht
    exact ⟨a, ha, rfl, rfl, ht, by simp⟩
  | @even d h z _ ih =>
    intro a ha he
    rw [pow_succ (2 : ℕ) d, Nat.mul_assoc (2^d) 2 a] at he
    obtain ⟨y, hy, ho, hn, hm, hf⟩ := ih (2*a) (by omega) he
    refine ⟨y, hy, ?_, ?_, hm, ?_⟩
    · rw [orbit_succ, ho, h_double]
    · rw [Inverse.odds, hn, ho]
      omega
    · rw [pow_succ (2 : ℕ) d, Nat.mul_assoc (2^d) 2 a, hf]
  | @odd d h z _ ih =>
    intro a ha he
    have eq : 2^d * (2*a) + 3 * (3^h * m * c) =
        2^d + 3 * (z + 3^h * i + 3^h * m * e) := by
      calc
        _ = 2^(d+1) * a + 3^(h+1) * m * c := by
          rw [pow_succ (2 : ℕ) d, pow_succ (3 : ℕ) h]
          ring
        _ = (2^d + 3*z) + 3^(h+1) * i + 3^(h+1) * m * e := he
        _ = _ := by rw [pow_succ (3 : ℕ) h]; ring
    have ht : 2^d * (2*a) ≡ 2^d * 1 [MOD 3] := by
      change 2^d * (2*a) % 3 = 2^d * 1 % 3
      rw [mul_one]
      omega
    have hc : Nat.Coprime 3 (2^d) := (show Nat.Coprime 3 2 by decide).pow_right _
    have hr : 2*a ≡ 1 [MOD 3] := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one ht
    change 2*a % 3 = 1 % 3 at hr
    let b := 2*a / 3
    have hb : 2*a = 1 + 3*b := by dsimp [b]; omega
    have hbpos : 0 < b := by omega
    have hbodd : b % 2 = 1 := by omega
    have hh : H b = a := by
      unfold H
      split <;> omega
    have ee : 2^d * b + 3^h * m * c = z + 3^h * i + 3^h * m * e := by
      rw [hb, mul_add, mul_one, show 2^d * (3*b) = 3 * (2^d * b) by ring] at eq
      omega
    obtain ⟨y, hy, ho, hn, hm, hf⟩ := ih b hbpos ee
    refine ⟨y, hy, ?_, ?_, hm, ?_⟩
    · rw [orbit_succ, ho, hh]
    · rw [Inverse.odds, hn, ho, hbodd]
    · rw [pow_succ (2 : ℕ) d, Nat.mul_assoc (2^d) 2 a, hb,
        pow_succ (3 : ℕ) h]
      calc
        _ = 2^d + 3 * (2^d * b) := by ring
        _ = _ := by rw [hf]; ring

theorem lift_offset {d h z m i : ℕ} (p : PossibleOffset d h z)
    (hc : z + 3^h * i ≡ 2^d * 4 [MOD 3^h * m]) :
    ∃ y ∈ Inverse.layer d, Inverse.odds d y = h ∧ y % m = i % m ∧
      2^d * 4 = 3^h * y + z := by
  let A := z + 3^h * i
  let B := 2^d * 4
  let M := 3^h * m
  have he : B + M * (A / M) = A + M * (B / M) := by
    change A % M = B % M at hc
    have ha := Nat.mod_add_div A M
    have hb := Nat.mod_add_div B M
    omega
  obtain ⟨y, _, ho, hn, hm, hf⟩ := realize p m i (A/M) (B/M) 4 (by decide) he
  exact ⟨y, (Inverse.mem_layer_iff _ _).mpr ho, hn, hm, hf⟩

theorem lift_affine {d m i : ℕ} (_hm : 0 < m) (hp : reachableViaAffine d m i) :
    ∃ y ∈ Inverse.layer d, y % m = i % m := by
  obtain ⟨_, _, p, hc⟩ := hp
  obtain ⟨y, hy, _, hm, _⟩ := lift_offset p hc
  exact ⟨y, hy, hm⟩

end CollatzDeltaOne.ShortCut
