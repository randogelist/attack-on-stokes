import CollatzUniformPrefixBound.Spine.Transform
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
BXM.3. We use counting measure on the residue ring and the unnormalized
positive-phase transform. The difference in Words is three times the
projection away from functions constant on each three-point fibre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped ComplexConjugate

section Cyclic
variable {D : ℕ} [NeZero D]

theorem cyclicFT_conv (p s : ZMod D → ℝ) (a : ZMod D) :
    cyclicFT (cyclicConv p s) a = cyclicFT p a * cyclicFT s a := by
  unfold cyclicFT
  rw [sum_mul]
  unfold cyclicConv
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  symm
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
  intro x
  change ((p y : ℂ) * ZMod.stdAddChar (a * y)) *
      ((s x : ℂ) * ZMod.stdAddChar (a * x)) =
    (p y : ℂ) * (s (x + y - y) : ℂ) * ZMod.stdAddChar (a * (x + y))
  rw [add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
  ring

theorem cyclicFT_translate (f : ZMod D → ℝ) (a t : ZMod D) :
    cyclicFT (fun x => f (x+t)) a = ZMod.stdAddChar (-(a*t)) * cyclicFT f a := by
  unfold cyclicFT
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro x
  change (f (x+t) : ℂ) * ZMod.stdAddChar (a*x) =
    ZMod.stdAddChar (-(a*t)) * ((f (x+t) : ℂ) * ZMod.stdAddChar (a*(x+t)))
  have ht : ZMod.stdAddChar (-(a*t)) * ZMod.stdAddChar (a*(x+t)) =
      ZMod.stdAddChar (a*x) := by
    rw [← AddChar.map_add_eq_mul, show -(a*t) + a*(x+t) = a*x by ring]
  rw [← ht]
  ring

private theorem conj_std (x : ZMod D) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

private theorem cyclicFT_norm_sq (f : ZMod D → ℝ) (a : ZMod D) :
    ((‖cyclicFT f a‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (f x : ℂ) * (f y : ℂ) * ZMod.stdAddChar (a * (x-y)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold cyclicFT
  rw [map_sum, sum_mul]
  refine sum_congr rfl ?_
  intro x _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro y _
  rw [map_mul (starRingEnd ℂ) (f y : ℂ) (ZMod.stdAddChar (a * y)),
    Complex.conj_ofReal, conj_std, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- Finite Parseval with the precise normalization used in BXM.3. -/
theorem cyclicFT_parseval (f : ZMod D → ℝ) :
    ∑ a, ‖cyclicFT f a‖ ^ 2 = (D : ℝ) * ∑ x, f x ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [cyclicFT_norm_sq]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm, sum_eq_single x]
  · rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),
      if_pos (sub_self x), ZMod.card, Complex.ofReal_pow]
    ring
  · intro y _ hne
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar D),
      if_neg (sub_ne_zero.mpr (Ne.symm hne))]
    simp
  · simp

theorem cyclic_l1_sq_le (f : ZMod D → ℝ) :
    (∑ x, |f x|) ^ 2 ≤ ∑ a, ‖cyclicFT f a‖ ^ 2 := by
  rw [cyclicFT_parseval]
  simpa only [one_mul, one_pow, sq_abs, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod D)) (fun _ => (1 : ℝ)) (fun x => |f x|)

end Cyclic

/-- The nonzero character on the three-point fibre is the primitive-frequency test. -/
theorem primitive_iff (h : ℕ) (a : Res h) :
    a * 3^h ≠ 0 ↔ ¬ 3 ∣ a.val := by
  have he : a * 3^h = ((3^h * a.val : ℕ) : Res h) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  apply not_congr
  rw [he, ZMod.natCast_eq_zero_iff]
  -- Separate the natural number from its modulus before expanding the power.
  generalize a.val = v
  rw [pow_succ (3 : ℕ) h]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^h) ?_⟩
    rw [hk, mul_assoc]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, mul_assoc]⟩

private theorem fibre_root (h : ℕ) (a : Res h) (ha : a * 3^h ≠ 0) :
    let z := ZMod.stdAddChar (-(a*3^h))
    z^2 + z + 1 = 0 := by
  let z := ZMod.stdAddChar (-(a*3^h))
  change z^2 + z + 1 = 0
  have hn : z ≠ 1 := by
    intro hz
    have hu : ZMod.stdAddChar (-(a*3^h)) = ZMod.stdAddChar (0 : Res h) :=
      hz.trans (AddChar.map_zero_eq_one _).symm
    exact ha (neg_eq_zero.mp (ZMod.injective_stdAddChar hu))
  have hd : (3 : Res h)^(h+1) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^(h+1))
  have hc : z^3 = 1 := by
    have ht : -(a*3^h) + -(a*3^h) + -(a*3^h) = 0 := by
      calc
        _ = -a * ((3 : Res h)^(h+1)) := by rw [pow_succ (3 : Res h) h]; ring
        _ = 0 := by rw [hd, mul_zero]
    have hu := congrArg (ZMod.stdAddChar (N := 3^(h+1))) ht
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_zero_eq_one] at hu
    change z * z * z = 1 at hu
    exact (show z^3 = z * z * z by ring).trans hu
  have hm : (z-1) * (z^2 + z + 1) = 0 := by
    calc
      _ = z^3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hc
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)

/-- No loss on primitive frequencies apart from the factor of three in diff. -/
theorem cyclicFT_diff (h : ℕ) (f : Res h → ℝ) (a : Res h) :
    cyclicFT (diff h f) a =
      if a * 3^h = 0 then 0 else 3 * cyclicFT f a := by
  have he : cyclicFT (diff h f) a =
      2 * cyclicFT f a - cyclicFT (fun x => f (x+3^h)) a -
        cyclicFT (fun x => f (x+2*3^h)) a := by
    simp only [cyclicFT, diff, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [he, cyclicFT_translate f a (3^h), cyclicFT_translate f a (2*3^h)]
  let z := ZMod.stdAddChar (-(a*3^h))
  have hz : ZMod.stdAddChar (-(a*(2*3^h))) = z^2 := by
    rw [show -(a*(2*3^h)) = -(a*3^h) + -(a*3^h) by ring, AddChar.map_add_eq_mul]
    exact (sq z).symm
  rw [hz]
  change 2 * cyclicFT f a - z * cyclicFT f a - z^2 * cyclicFT f a = _
  by_cases ha : a * 3^h = 0
  · have hz1 : z = 1 := by unfold z; rw [ha, neg_zero, AddChar.map_zero_eq_one]
    rw [if_pos ha, hz1]
    ring
  · have hsum : z^2 + z + 1 = 0 := fibre_root h a ha
    rw [if_neg ha]
    calc
      _ = 3 * cyclicFT f a - (z^2 + z + 1) * cyclicFT f a := by ring
      _ = _ := by rw [hsum, zero_mul, sub_zero]

/-- The prefix only enters through its second moment. There is no condition on
the nonprimitive suffix frequencies, including its total mass. -/
theorem fourier_energy (h : ℕ) (p s : Res h → ℝ) (E B : ℝ)
    (hE : (3 : ℝ)^(h+1) * (∑ x, p x ^ 2) ≤ E^2) (he : 0 ≤ E) (hB : 0 ≤ B)
    (hs : ∀ a : Res h, a * 3^h ≠ 0 → ‖cyclicFT s a‖ ≤ B) :
    ∑ x, |diff h (cyclicConv p s) x| ≤ 3 * E * B := by
  have point (a : Res h) :
      ‖cyclicFT (diff h (cyclicConv p s)) a‖^2 ≤
        (3 * B)^2 * ‖cyclicFT p a‖^2 := by
    rw [cyclicFT_diff]
    by_cases ha : a * 3^h = 0
    · rw [if_pos ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [if_neg ha, cyclicFT_conv, norm_mul, norm_mul, Complex.norm_ofNat]
      calc
        _ ≤ (3 * (‖cyclicFT p a‖ * B))^2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hs a ha) (norm_nonneg _)) (by norm_num)) 2
        _ = _ := by ring
  have hprefix : ∑ a, ‖cyclicFT p a‖ ^ 2 ≤ E ^ 2 := by
    rw [cyclicFT_parseval]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hE
  have hl : 0 ≤ ∑ x, |diff h (cyclicConv p s) x| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hr : 0 ≤ 3 * E * B := by positivity
  apply (sq_le_sq₀ hl hr).mp
  calc
    _ ≤ ∑ a, ‖cyclicFT (diff h (cyclicConv p s)) a‖^2 := cyclic_l1_sq_le _
    _ ≤ ∑ a, (3 * B)^2 * ‖cyclicFT p a‖^2 := sum_le_sum (fun a _ => point a)
    _ = (3 * B)^2 * ∑ a, ‖cyclicFT p a‖^2 := (mul_sum _ _ _).symm
    _ ≤ (3 * B)^2 * E^2 := mul_le_mul_of_nonneg_left hprefix (sq_nonneg _)
    _ = _ := by ring

end CollatzUniformPrefixBound
end
