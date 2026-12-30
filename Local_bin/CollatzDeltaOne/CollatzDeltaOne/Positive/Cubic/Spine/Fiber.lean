import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Spine.Cut

/-!
For a positive endpoint, the one final divisibility test detects precisely
the realizable words.  Word order is forward order, so the first bit is
the last inverse step to reconstruct.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def legal {t : ℕ} (w : Word t) (y : ℕ) : Prop :=
  2^t * y % 3^(wt w) = offset w % 3^(wt w)

private theorem drop_multiple (a d b : ℕ) : a + d*b ≡ a [MOD d] := by
  change (a+d*b) % d = a % d
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right d b), add_zero, Nat.mod_mod]

theorem legal_tail {t y : ℕ} {w : Word (t+1)} (hw : legal w y) :
    legal (Fin.tail w) y := by
  have hd : 3^wt (Fin.tail w) ∣ 3^wt w := by
    rw [wt, pow_add]
    exact dvd_mul_right _ _
  have hm : 2^(t+1) * y ≡ offset w [MOD 3^wt (Fin.tail w)] :=
    Nat.ModEq.of_dvd hd hw
  rw [offset, show (2 : ℕ)^(t+1) * y = 2 * (2^t * y) by rw [pow_succ]; ring] at hm
  have hc : Nat.Coprime (3^wt (Fin.tail w)) 2 :=
    (show Nat.Coprime 3 2 by decide).pow_left _
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    (hm.trans (drop_multiple _ _ _))

private theorem odd_residue {t y x B h : ℕ}
    (ha : 2^t * y = 3^h * x + B)
    (hc : 2^(t+1) * y ≡ 2*B + 3^h [MOD 3^(h+1)]) :
    x % 3 = 2 := by
  have he : 2^(t+1) * y = 3^h * (2*x) + 2*B := by
    rw [show (2 : ℕ)^(t+1) * y = 2 * (2^t * y) by rw [pow_succ]; ring, ha]
    ring
  rw [he, Nat.add_comm (2*B), pow_succ (3 : ℕ)] at hc
  have hm := Nat.ModEq.add_right_cancel' (2*B) hc
  have hd : 0 < (3 : ℕ)^h := by positivity
  have hlt : (3 : ℕ)^h < 3^h * 3 := by omega
  change (3^h * (2*x)) % (3^h * 3) = 3^h % (3^h * 3) at hm
  rw [Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hlt] at hm
  have hh : (2*x) % 3 = 1 :=
    Nat.eq_of_mul_eq_mul_left hd (hm.trans (Nat.mul_one _).symm)
  omega

private theorem parity_tail (t x : ℕ) :
    Fin.tail (parityWord (t+1) x) = parityWord t (H x) := by
  funext i
  change decide (orbit (i.val+1) x % 2 ≠ 0) = decide (orbit i.val (H x) % 2 ≠ 0)
  rw [orbit_succ_first]

private theorem parity_cons {t n x : ℕ} {w : Word (t+1)}
    (hH : H n = x) (hb : decide (n % 2 ≠ 0) = w 0)
    (hu : parityWord t x = Fin.tail w) :
    parityWord (t+1) n = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hb
  · have he : Fin.tail (parityWord (t+1) n) = Fin.tail w := by
      rw [parity_tail, hH, hu]
    exact congrFun he j

theorem legal_iff {t y : ℕ} (w : Word t) (hy : 0 < y) :
    legal w y ↔ ∃ x : ℕ, 0 < x ∧ orbit t x = y ∧ parityWord t x = w := by
  constructor
  · intro hw
    induction t with
    | zero =>
      refine ⟨y, hy, rfl, ?_⟩
      funext i
      exact Fin.elim0 i
    | succ t ih =>
      obtain ⟨x,hx,ho,hu⟩ := ih (Fin.tail w) (legal_tail hw)
      cases hb : w 0 with
      | false =>
        refine ⟨2*x, by omega, ?_, parity_cons (h_double x) ?_ hu⟩
        · rw [orbit_succ_first, h_double, ho]
        · simp [hb, show 2*x % 2 = 0 by omega]
      | true =>
        have ha := parityWord_affine t x
        rw [ho, hu] at ha
        unfold legal at hw
        rw [offset, wt, hb, Bool.toNat_true, Nat.mul_one] at hw
        have hx3 := odd_residue ha hw
        let n := 2 * (x / 3) + 1
        have hH : H n = x := by
          rw [show n = 2 * (x / 3) + 1 from rfl, h_double_add_one]
          omega
        refine ⟨n, by unfold n; omega, ?_, parity_cons hH ?_ hu⟩
        · rw [orbit_succ_first, hH, ho]
        · simp [hb, show n % 2 ≠ 0 by unfold n; omega]
  · rintro ⟨x, _, rfl, rfl⟩
    unfold legal
    rw [parityWord_affine, Nat.add_comm (3^wt (parityWord t x) * x)]
    exact drop_multiple _ _ _

theorem parity_weight (t x : ℕ) : wt (parityWord t x) = Inverse.odds t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [wt, parity_tail, ih, Inverse.odds_cut t 1 x]
    change Inverse.odds t (H x) + (decide (x % 2 ≠ 0)).toNat =
      Inverse.odds t (H x) + (0 + x % 2)
    by_cases he : x % 2 = 0
    · simp [he]
    · simp [show x % 2 = 1 by omega]

theorem parity_injective {t x z : ℕ} (ho : orbit t x = orbit t z)
    (hp : parityWord t x = parityWord t z) : x = z := by
  have hx := parityWord_affine t x
  rw [ho, hp, parityWord_affine t z] at hx
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3 : ℕ)^wt (parityWord t z))
    (Nat.add_right_cancel hx.symm)

theorem word_sum (t y : ℕ) (hy : 0 < y) :
    (∑ w : Word t, if legal w y then (3 : ℝ)^(wt w) / 2^t else 0) =
      Inverse.atNode t y := by
  rw [← sum_filter]
  symm
  unfold Inverse.atNode
  refine sum_bij (fun n _ => parityWord t n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,ho⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_univ _, (legal_iff _ hy).mpr
      ⟨n, (mem_Icc.mp hn).1, ho, rfl⟩⟩
  · intro n hn m hm he
    exact parity_injective ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm) he
  · intro w hw
    obtain ⟨n,hpos,ho,he⟩ := (legal_iff w hy).mp (mem_filter.mp hw).2
    refine ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, ?_⟩, ho⟩, he⟩
    have hp : 0 < (3 : ℕ)^Inverse.odds t n := by positivity
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ 3^Inverse.odds t n * n := Nat.mul_le_mul_right _ hp
      _ ≤ 2^t * orbit t n := Inverse.affine_le t n
      _ = y * 2^t := by rw [ho, Nat.mul_comm]
  · intro n _
    rw [Inverse.factor, parity_weight]

end CollatzDeltaOne.Positive.Cubic
end
