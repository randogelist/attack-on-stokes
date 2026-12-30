import CollatzDeltaOne.Positive.Cubic.Spine.Fiber
import CollatzDeltaOne.Positive.Spine.Average

/-!
Adding one inverse bit splits each legal word among the three lifts of its
offset.  The odd branch selects exactly the lift at 2^t y - 2·3^h.
All sums here include zero as a possible endpoint.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def full (t y : ℕ) : ℝ :=
  ∑ w : Word t, if legal w y then (3 : ℝ)^(wt w)/2^t else 0

theorem full_eq (t y : ℕ) (hy : 0 < y) : full t y = Inverse.atNode t y :=
  word_sum t y hy

private def resPoint (t y h : ℕ) : Res h := (2 : Res h)^t * y - 2*3^h

private def hit {t h : ℕ} (w : Word t) (v : Res h) : ℝ :=
  if (offset w : Res h) = v then 1 else 0

private def signedHit {t h : ℕ} (w : Word t) (v : Res h) : ℝ :=
  2 * hit w v - hit w (v + 3^h) - hit w (v + 2*3^h)

private theorem freq_sum (t h : ℕ) (v : Res h) :
    (freq t h v : ℝ) = ∑ w : Word t, if wt w = h then hit w v else 0 := by
  unfold freq hit
  calc
    _ = ∑ _w ∈ (univ.filter fun w : Word t => wt w = h ∧ (offset w : Res h) = v),
        (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro w _
      by_cases hw : wt w = h <;> simp [hw]

private theorem diff_sum (t h : ℕ) (v : Res h) :
    diff h (fun u => (freq t h u : ℝ)) v =
      ∑ w : Word t, if wt w = h then signedHit w v else 0 := by
  unfold diff
  simp only [freq_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro w _
  by_cases hw : wt w = h <;> simp [hw, signedHit]

private theorem joint_sum (t y : ℕ) :
    jointStep t y = ∑ w : Word t, (3 : ℝ)^wt w / 2^(t+1) *
      signedHit w (resPoint t y (wt w)) := by
  unfold jointStep
  simp only [diff_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  rw [sum_eq_single (wt w)]
  · rw [if_pos rfl]
    <;> rfl
  · intro h _ hne
    rw [if_neg (Ne.symm hne), mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (Nat.lt_succ_of_le (wt_le w)))).elim

private theorem indicator_lifts (A B D M : ℕ) (hd : 0 < D) (hm : M = D * 3) :
    (if A % D = B % D then (1 : ℝ) else 0) =
      (if (B : ZMod M) = (A : ZMod M) - 2*(D : ZMod M) then 1 else 0) +
      (if (B : ZMod M) = (A : ZMod M) - D then 1 else 0) +
      (if (B : ZMod M) = A then 1 else 0) := by
  subst M
  letI : NeZero (D*3) := ⟨ne_of_gt (by positivity)⟩
  let z : ZMod (D*3) := (A : ZMod (D*3)) - B
  have hg : z.val + B ≡ A [MOD D] := by
    refine Nat.ModEq.of_dvd (dvd_mul_right D 3) ?_
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact sub_add_cancel (A : ZMod (D*3)) (B : ZMod (D*3))
  have hz : A % D = B % D ↔ D ∣ z.val := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro he
      apply Nat.ModEq.add_right_cancel' B
      rw [zero_add]
      exact hg.trans he
    · intro he
      have hu := he.add_right B
      rw [zero_add] at hu
      exact hg.symm.trans hu
  have hk : D ∣ z.val ↔ z.val = 2*D ∨ z.val = D ∨ z.val = 0 := by
    constructor
    · rintro ⟨k, he⟩
      have hl := ZMod.val_lt z
      rw [he] at hl
      have hlt : k < 3 := by
        by_contra! h
        exact (not_le_of_gt hl) (Nat.mul_le_mul_left D h)
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        simp [he, Nat.mul_comm D 2]
    · rintro (he | he | he)
      · rw [he]; exact dvd_mul_left _ _
      · simpa only [he] using (dvd_refl D)
      · rw [he]; exact dvd_zero _
  have hv (c : ℕ) (hc : c < D*3) :
      ((B : ZMod (D*3)) = (A : ZMod (D*3)) - c) ↔ z.val = c := by
    have hsub : ((B : ZMod (D*3)) = (A : ZMod (D*3)) - c) ↔ z = (c : ZMod (D*3)) := by
      unfold z
      constructor
      · intro he; rw [he]; ring
      · intro he; rw [← he]; ring
    rw [hsub]
    constructor
    · intro he; rw [he, ZMod.val_natCast_of_lt hc]
    · intro he
      exact (ZMod.natCast_zmod_val z).symm.trans (congrArg (fun u : ℕ => (u : ZMod (D*3))) he)
  have h₂ := hv (2*D) (by omega)
  have h₁ := hv D (by omega)
  have h₀ := hv 0 (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₂
  rw [Nat.cast_zero, sub_zero] at h₀
  simp only [hz, hk, h₂, h₁, h₀]
  by_cases he : z.val = 2*D
  · have hf : z.val ≠ D := by omega
    have hg₀ : z.val ≠ 0 := by omega
    have hor : z.val = 2*D ∨ z.val = D ∨ z.val = 0 := Or.inl he
    simp only [if_pos hor, if_pos he, if_neg hf, if_neg hg₀, add_zero]
  by_cases hf : z.val = D
  · have hg₀ : z.val ≠ 0 := by omega
    have hor : z.val = 2*D ∨ z.val = D ∨ z.val = 0 := Or.inr (Or.inl hf)
    simp only [if_pos hor, if_neg he, if_pos hf, if_neg hg₀, zero_add, add_zero]
  by_cases hg₀ : z.val = 0
  · have hor : z.val = 2*D ∨ z.val = D ∨ z.val = 0 := Or.inr (Or.inr hg₀)
    simp only [if_pos hor, if_neg he, if_neg hf, if_pos hg₀, zero_add]
  · have hor : ¬ (z.val = 2*D ∨ z.val = D ∨ z.val = 0) := by omega
    simp only [if_neg hor, if_neg he, if_neg hf, if_neg hg₀, zero_add]

/-- Compare the propositions, even when the indicators use different
decision procedures for the same residue equality. -/
private theorem indicator_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) : @ite ℝ P dP 1 0 = @ite ℝ Q dQ 1 0 := by
  cases dP with
  | isTrue hp =>
    cases dQ with
    | isTrue _ => rfl
    | isFalse hn => exact (hn (h.mp hp)).elim
  | isFalse hn =>
    cases dQ with
    | isTrue hq => exact (hn (h.mpr hq)).elim
    | isFalse _ => rfl

private theorem old_split {t : ℕ} (w : Word t) (y : ℕ) :
    (if legal w y then (1 : ℝ) else 0) =
      hit w (resPoint t y (wt w)) + hit w (resPoint t y (wt w) + 3^wt w) +
        hit w (resPoint t y (wt w) + 2*3^wt w) := by
  have h₁ : resPoint t y (wt w) + 3^wt w =
      (2 : Res (wt w))^t * y - 3^wt w := by unfold resPoint; ring
  have h₀ : resPoint t y (wt w) + 2*3^wt w =
      (2 : Res (wt w))^t * y := by unfold resPoint; ring
  rw [h₁, h₀]
  have hh := indicator_lifts (2^t*y) (offset w) (3^wt w) (3^(wt w+1))
    (by positivity) (pow_succ _ _)
  refine Eq.trans ?_ (hh.trans ?_)
  · apply indicator_congr
    exact Iff.rfl
  · simp only [hit, resPoint, Res]
    refine congrArg₂ (fun a b : ℝ => a + b)
      (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_) ?_
    all_goals
      apply indicator_congr
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> exact Iff.rfl

private theorem odd_legal {t : ℕ} (w : Word t) (y : ℕ) :
    legal (Fin.cons true w : Word (t+1)) y ↔ (offset w : Res (wt w)) = resPoint t y (wt w) := by
  have hmod : 2 * offset w + 3^wt w ≡
      2 * (offset w + 2 * 3^wt w) [MOD 3^(wt w + 1)] := by
    rw [show 2 * (offset w + 2 * 3^wt w) =
      (2 * offset w + 3^wt w) + 3^(wt w + 1) by rw [pow_succ]; ring]
    have hz : 3^(wt w + 1) ≡ 0 [MOD 3^(wt w + 1)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [Nat.add_zero] using hz.symm.add_left (2 * offset w + 3^wt w)
  have hc : Nat.Coprime (3^(wt w + 1)) 2 :=
    (show Nat.Coprime 3 2 by decide).pow_left _
  unfold legal resPoint
  simp only [wt, offset, Fin.tail_cons, Fin.cons_zero, Bool.toNat_true, Nat.mul_one]
  rw [show (2 : ℕ)^(t+1) * y = 2 * (2^t * y) by rw [pow_succ]; ring, eq_sub_iff_add_eq]
  constructor
  · intro h
    have hi : 2 * (2^t * y) ≡ 2 * offset w + 3^wt w [MOD 3^(wt w + 1)] := h
    have h' := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (hi.trans hmod)
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'.symm
    push_cast at he
    exact he
  · intro he
    have ha : ((offset w + 2 * 3^wt w : ℕ) : Res (wt w)) =
        ((2^t * y : ℕ) : Res (wt w)) := by push_cast; exact he
    have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mp ha
    exact (hu.symm.mul_left 2).trans hmod.symm

private theorem even_legal {t : ℕ} (w : Word t) (y : ℕ) :
    legal (Fin.cons false w : Word (t+1)) y ↔ legal w y := by
  constructor
  · intro hw
    simpa only [Fin.tail_cons] using legal_tail hw
  · intro hw
    unfold legal
    simp only [wt, offset, Fin.tail_cons, Fin.cons_zero, Bool.toNat_false, Nat.add_zero,
      Nat.mul_zero]
    rw [show (2 : ℕ)^(t+1) * y = 2 * (2^t * y) by rw [pow_succ]; ring]
    exact (show 2^t * y ≡ offset w [MOD 3^wt w] from hw).mul_left 2

private def fee {t : ℕ} (w : Word t) (y : ℕ) : ℝ :=
  if legal w y then (3 : ℝ)^wt w / 2^t else 0

private theorem split_full (t y : ℕ) :
    full (t+1) y = ∑ w : Word t, (fee (Fin.cons true w : Word (t+1)) y + fee (Fin.cons false w : Word (t+1)) y) := by
  let e : (Bool × Word t) ≃ Word (t+1) := Fin.consEquiv (fun _ : Fin (t+1) => Bool)
  change (∑ w : Word (t+1), fee w y) = _
  have hb : (univ : Finset Bool) = {true, false} := by decide
  rw [← Equiv.sum_comp e (fun w => fee w y), Fintype.sum_prod_type, hb,
    sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton,
    sum_add_distrib]
  <;> rfl

private theorem fee_step {t : ℕ} (w : Word t) (y : ℕ) :
    fee (Fin.cons true w : Word (t+1)) y + fee (Fin.cons false w : Word (t+1)) y - fee w y =
       (3 : ℝ)^wt w / 2^(t+1) * signedHit w (resPoint t y (wt w)) := by
  have ho : fee (Fin.cons true w : Word (t+1)) y =
      (3 : ℝ)^(wt w + 1) / 2^(t+1) * hit w (resPoint t y (wt w)) := by
    by_cases h : (offset w : Res (wt w)) = resPoint t y (wt w) <;>
      simp [fee, hit, odd_legal, h, wt]
  have he : fee (Fin.cons false w : Word (t+1)) y =
      (3 : ℝ)^wt w / 2^(t+1) * (if legal w y then 1 else 0) := by
    unfold fee
    simp only [even_legal, wt, Fin.tail_cons, Fin.cons_zero, Bool.toNat_false,
      Nat.add_zero, mul_ite, mul_one, mul_zero]
  have hp : fee w y =
      (3 : ℝ)^wt w / 2^t * (if legal w y then 1 else 0) := by
    simp only [fee, mul_ite, mul_one, mul_zero]
  rw [ho, he, hp, old_split, signedHit, pow_succ (3 : ℝ), pow_succ (2 : ℝ)]
  field_simp <;> ring

theorem full_step (t y : ℕ) : full (t+1) y - full t y = jointStep t y := by
  rw [split_full, joint_sum]
  change (∑ w : Word t, (fee (Fin.cons true w : Word (t+1)) y + fee (Fin.cons false w : Word (t+1)) y)) -
      (∑ w : Word t, fee w y) = _
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun w _ => fee_step w y)

end CollatzDeltaOne.Positive.Cubic
end
