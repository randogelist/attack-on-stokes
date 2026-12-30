import CollatzDeltaOne.ShortCut.Average.Spine.WordCode
import CollatzDeltaOne.ShortCut.Average.Spine.Representatives

/-! Realizing a prescribed forward parity word at an integer endpoint. -/
namespace CollatzDeltaOne.ShortCut.Average

open CollatzAP CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Reducing the endpoint congruence by the first bit leaves the
congruence for the tail, since two is a unit modulo powers of three. -/
private theorem tail_congruence {t y : ℕ} {u : Word t} {b : Bool}
    (hc : 2 * (2^t * y) ≡ 2 * offset u + 3^wt u * b.toNat [MOD 3^(wt u + b.toNat)]) :
    2^t * y ≡ offset u [MOD 3^wt u] := by
  have hd : (3:ℕ)^wt u ∣ 3^(wt u + b.toNat) := by
    rw [pow_add]
    exact dvd_mul_right _ _
  have hp : Nat.Coprime (3^wt u) 2 :=
    (show Nat.Coprime 3 2 by decide).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime hp.gcd_eq_one
  change (2 * (2^t * y)) % (3^wt u) = (2 * offset u) % (3^wt u)
  change (2 * (2^t * y)) % (3^(wt u + b.toNat)) =
    (2 * offset u + 3^wt u * b.toNat) % (3^(wt u + b.toNat)) at hc
  rw [← Nat.mod_mod_of_dvd (2 * (2^t * y)) hd, hc, Nat.mod_mod_of_dvd _ hd,
    Nat.add_mul_mod_self_left]

/-- After realizing the tail at v, the extra ternary digit determines
whether the required odd inverse step is legal. -/
private theorem realize_head {d c v : ℕ} (b : Bool) (hd : 0 < d)
    (hc : 2 * (d*v+c) ≡ 2*c + d*b.toNat [MOD d * 3^b.toNat]) :
    ∃ n : ℕ, H n = v ∧ n % 2 = b.toNat := by
  cases b with
  | false =>
    have he : (2*v) % 2 = 0 := by omega
    refine ⟨2*v, ?_, he⟩
    rw [H, if_pos he]
    omega
  | true =>
    simp only [Bool.toNat_true, pow_one, Nat.mul_one] at hc
    rw [show 2 * (d*v+c) = d*(2*v) + 2*c by ring, Nat.add_comm (2*c) d] at hc
    have he : (d*(2*v)) % (d*3) = d % (d*3) :=
      Nat.ModEq.add_right_cancel' (2*c) hc
    rw [Nat.mod_eq_of_lt (show d < d*3 by omega)] at he
    have hh := Nat.mod_add_div (d*(2*v)) (d*3)
    rw [he] at hh
    have hv : 1 + 3 * ((d*(2*v)) / (d*3)) = 2*v := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      exact hh
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 + 3*n = 2*v := ⟨_, hv⟩
    have ho : n % 2 = 1 := by omega
    refine ⟨n, ?_, ho⟩
    rw [H, if_neg (show n % 2 ≠ 0 by omega)]
    omega

theorem realize_word {t y : ℕ} (w : Word t) (hy : 0 < y)
    (hc : 2^t * y ≡ offset w [MOD 3^wt w]) :
    ∃ n : ℕ, orbit t n = y ∧ parityWord t n = w := by
  induction t generalizing y with
  | zero => exact ⟨y, rfl, Subsingleton.elim _ _⟩
  | succ t ih =>
    rw [wt, offset, show (2:ℕ)^(t+1) * y = 2 * (2^t * y) by ring] at hc
    have ht := tail_congruence (u := Fin.tail w) (b := w 0) hc
    obtain ⟨v, hv, hw⟩ := ih (y := y) (Fin.tail w) hy ht
    have ha := parityWord_affine t v
    rw [hv, hw] at ha
    rw [ha, pow_add] at hc
    obtain ⟨n, hn, hb⟩ := realize_head (w 0)
      (by positivity : 0 < (3:ℕ)^wt (Fin.tail w)) hc
    refine ⟨n, ?_, ?_⟩
    · rw [orbit_succ_first, hn, hv]
    · funext i
      cases i using Fin.cases with
      | zero =>
        change decide (n % 2 ≠ 0) = w 0
        rw [hb]
        cases w 0 <;> rfl
      | succ i =>
        change decide (orbit (i.val+1) n % 2 ≠ 0) = w i.succ
        rw [orbit_succ_first, hn]
        exact congrFun hw i

end CollatzDeltaOne.ShortCut.Average
