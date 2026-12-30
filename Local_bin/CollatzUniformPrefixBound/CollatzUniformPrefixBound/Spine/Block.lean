import CollatzUniformPrefixBound.Spine.Words

/-! Splitting a shortcut parity word in forward time. -/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

def firstBit (n : ℕ) : Bool × Word n ≃ Word (n+1) :=
  Fin.consEquiv (fun _ : Fin (n+1) => Bool)

@[simp] theorem wt_head {n : ℕ} (b : Bool) (w : Word n) :
    wt (firstBit n (b,w)) = wt w + b.toNat := by
  have he : (firstBit n (b,w)) 0 = b ∧ Fin.tail (firstBit n (b,w)) = w :=
    ⟨congrArg Prod.fst ((firstBit n).symm_apply_apply (b,w)),
     congrArg Prod.snd ((firstBit n).symm_apply_apply (b,w))⟩
  rw [wt, he.1, he.2]

@[simp] theorem offset_head {n : ℕ} (b : Bool) (w : Word n) :
    offset (firstBit n (b,w)) = 2 * offset w + 3^wt w * b.toNat := by
  have he : (firstBit n (b,w)) 0 = b ∧ Fin.tail (firstBit n (b,w)) = w :=
    ⟨congrArg Prod.fst ((firstBit n).symm_apply_apply (b,w)),
     congrArg Prod.snd ((firstBit n).symm_apply_apply (b,w))⟩
  rw [offset, he.1, he.2]

theorem sum_cons {A : Type} [AddCommMonoid A] (n : ℕ) (f : Word (n+1) → A) :
    (∑ w, f w) = ∑ w : Word n, (f (firstBit n (false,w)) + f (firstBit n (true,w))) := by
  rw [← Equiv.sum_comp (firstBit n) f, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib]
  exact add_comm _ _

theorem word_split {A : Type} [AddCommMonoid A] (a b : ℕ) (f : ℕ → ℕ → A) :
    (∑ w : Word (a+b), f (wt w) (offset w)) =
      ∑ u : Word a, ∑ v : Word b,
        f (wt u + wt v) (2^a * offset v + 3^wt v * offset u) := by
  induction a generalizing f with
  | zero =>
    calc
      _ = ∑ w : Word b, f (wt w) (offset w) :=
        congrArg (fun n : ℕ => ∑ w : Word n, f (wt w) (offset w)) (Nat.zero_add b)
      _ = _ := by simp [wt, offset, Word, Fintype.card_fun]
  | succ a ih =>
    rw [Nat.succ_add]
    rw [sum_cons (a+b), sum_cons a]
    simp only [wt_head, offset_head, Bool.toNat_false, Bool.toNat_true,
      mul_zero, mul_one, add_zero]
    rw [ih (fun h x => f h (2*x) + f (h+1) (2*x+3^h))]
    refine sum_congr rfl ?_
    intro u _
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro v _
    rw [pow_add (3 : ℕ) (wt u) (wt v), pow_succ (2 : ℕ) a]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (f (wt u + wt v)) (by ring)
    · exact congrArg₂ f (by omega) (by ring)

theorem weight_moment (n : ℕ) (x : ℝ) :
    (∑ w : Word n, x^wt w) = (1+x)^n := by
  induction n with
  | zero => simp [wt, Word, Fintype.card_fun]
  | succ n ih =>
    rw [sum_cons]
    simp only [wt_head, Bool.toNat_false, Bool.toNat_true, add_zero, pow_succ,
      sum_add_distrib, ← sum_mul, ih]
    ring

theorem offset_moment (n : ℕ) :
    4 * (∑ w : Word n, (offset w : ℝ)) = (n : ℝ) * (4:ℝ)^n := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [sum_cons]
    simp only [offset_head, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sum_add_distrib,
      ← mul_sum, weight_moment, Nat.cast_succ, pow_succ]
    rw [show (1:ℝ)+3=4 by norm_num]
    linear_combination 4 * ih

/-- At fixed weight the low bit of the offset determines the first bit. -/
theorem offset_injective {n : ℕ} (u v : Word n)
    (hw : wt u = wt v) (ho : offset u = offset v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨⟨b,x⟩,rfl⟩ := (firstBit n).surjective u
    obtain ⟨⟨c,y⟩,rfl⟩ := (firstBit n).surjective v
    rw [wt_head, wt_head] at hw
    rw [offset_head, offset_head] at ho
    have odd3 (j : ℕ) : (3^j : ℕ) % 2 = 1 := by
      induction j with
      | zero => decide
      | succ j ih' => rw [pow_succ]; omega
    have hbc : b = c := by
      have hx := odd3 (wt x)
      have hy := odd3 (wt y)
      cases b <;> cases c <;>
        simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one] at ho <;>
        first | rfl | omega
    subst c
    have hs : wt x = wt y := Nat.add_right_cancel hw
    rw [hs] at ho
    have hx : offset x = offset y := by omega
    rw [ih x y hs hx]

def slice (n i : ℕ) : Finset (Word n) := univ.filter (fun w => wt w = i)

@[simp] theorem mem_slice {n i : ℕ} (w : Word n) : w ∈ slice n i ↔ wt w = i := by
  simp [slice]

theorem slice_bound (n i : ℕ) : ((slice n i).card : ℝ) ≤ (2:ℝ)^n := by
  have hc : (slice n i).card ≤ (2:ℕ)^n := by
    simpa [Word, Fintype.card_fun] using (card_le_univ (slice n i))
  exact_mod_cast hc

theorem tilt (n i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((slice n i).card : ℝ) * x^i ≤ (1+x)^n := by
  calc
    _ = ∑ w ∈ slice n i, x^wt w := by
      calc
        _ = ∑ _w ∈ slice n i, x^i := by rw [sum_const, nsmul_eq_mul]
        _ = _ := sum_congr rfl (fun w hw => by rw [(mem_slice w).mp hw])
    _ ≤ ∑ w : Word n, x^wt w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pow_nonneg hx _)
    _ = _ := weight_moment n x

end CollatzUniformPrefixBound
end
