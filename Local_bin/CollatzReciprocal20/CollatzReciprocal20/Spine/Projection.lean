import Mathlib

/-!
The transform is Mathlib's counting-measure DFT on the residue ring.
The residual below is three times the deviation from lift averaging.
-/

namespace CollatzRS20
open Finset

section Convolution
variable {D : ℕ} [NeZero D]

theorem bxm_dft_shift (g : ZMod D → ℂ) (a k : ZMod D) :
    ZMod.dft (fun x => g (x + a)) k = ZMod.stdAddChar (a * k) * ZMod.dft g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ ?_
  intro x
  change ZMod.stdAddChar (-(x * k)) * g (x + a) =
    ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((x + a) * k)) * g (x + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul,
    show a * k + -((x + a) * k) = -(x * k) by ring]

noncomputable def bxmConvolution (s p : ZMod D → ℂ) (x : ZMod D) : ℂ :=
  ∑ v : ZMod D, s v * p (x - v)

theorem bxm_dft_convolution (s p : ZMod D → ℂ) (k : ZMod D) :
    ZMod.dft (bxmConvolution s p) k = ZMod.dft s k * ZMod.dft p k := by
  calc
    _ = ∑ v : ZMod D, s v * ZMod.dft (fun x => p (x + -v)) k := by
      simp only [ZMod.dft_apply, smul_eq_mul, bxmConvolution, sub_eq_add_neg, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro v _
      refine sum_congr rfl ?_
      intro x _
      ring
    _ = _ := by
      rw [ZMod.dft_apply s, sum_mul]
      refine sum_congr rfl ?_
      intro v _
      rw [bxm_dft_shift p (-v) k, neg_mul, smul_eq_mul]
      ring

end Convolution

section Projection
variable {q : ℕ} [NeZero (3 * q)]

noncomputable def bxmResidual (g : ZMod (3 * q) → ℂ) (x : ZMod (3 * q)) : ℂ :=
  3 * g x - (g x + g (x + q) + g (x + 2 * (q : ZMod (3 * q))))

/-- Identify the inactive modes using ordinary divisibility. -/
theorem bxm_inactive_iff (k : ZMod (3 * q)) :
    (q : ZMod (3 * q)) * k = 0 ↔ 3 ∣ k.val := by
  have hq : 0 < q := by
    have := NeZero.ne (3 * q)
    omega
  calc
    _ ↔ ((↑(q * k.val : ℕ) : ZMod (3 * q))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ ↔ 3 * q ∣ q * k.val := ZMod.natCast_eq_zero_iff _ _
    _ ↔ 3 ∣ k.val := by
      constructor
      · rintro ⟨d, hd⟩
        exact ⟨d, Nat.eq_of_mul_eq_mul_left hq (by rw [hd]; ring)⟩
      · rintro ⟨d, hd⟩
        exact ⟨d, by rw [hd]; ring⟩

/-- The nontrivial characters of the lift subgroup sum to zero. -/
private theorem bxm_three_characters (k : ZMod (3 * q))
    (hk : (q : ZMod (3 * q)) * k ≠ 0) :
    1 + ZMod.stdAddChar ((q : ZMod (3 * q)) * k) +
      ZMod.stdAddChar ((q : ZMod (3 * q)) * k)^2 = 0 := by
  let a := (q : ZMod (3 * q)) * k
  have ha : a + a + a = 0 := by
    calc
      _ = ((↑(3 * q : ℕ) : ZMod (3 * q))) * k := by
        dsimp only [a]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ = _ := by rw [ZMod.natCast_self, zero_mul]
  have hne : ZMod.stdAddChar a ≠ 1 := by
    intro he
    apply hk
    change a = 0
    apply ZMod.injective_stdAddChar
    rw [he, AddChar.map_zero_eq_one]
  have hc : ZMod.stdAddChar a ^ 3 = 1 := by
    calc
      _ = ZMod.stdAddChar (a + a + a) := by
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        ring
      _ = 1 := by rw [ha, AddChar.map_zero_eq_one]
  have hz : (ZMod.stdAddChar a - 1) *
      (1 + ZMod.stdAddChar a + ZMod.stdAddChar a ^ 2) = 0 := by
    calc
      _ = ZMod.stdAddChar a ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hc
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- For q = 3^h, the modes kept here are exactly the primitive modes. -/
theorem bxm_dft_residual (g : ZMod (3 * q) → ℂ) (k : ZMod (3 * q)) :
    ZMod.dft (bxmResidual g) k =
      if (q : ZMod (3 * q)) * k = 0 then 0 else 3 * ZMod.dft g k := by
  let c : ZMod (3 * q) := q
  have he : ZMod.dft (bxmResidual g) k =
      (3 - (1 + ZMod.stdAddChar (c * k) + ZMod.stdAddChar (c * k)^2)) *
        ZMod.dft g k := by
    change ZMod.dft ((fun x => (3 : ℂ) * g x) -
      (g + (fun x => g (x + c)) + (fun x => g (x + 2 * c)))) k = _
    rw [map_sub, map_add, map_add, Pi.sub_apply, Pi.add_apply, Pi.add_apply,
      ZMod.dft_const_mul (3 : ℂ) g, bxm_dft_shift g c k, bxm_dft_shift g (2 * c) k,
      show 2 * c * k = c * k + c * k by ring, AddChar.map_add_eq_mul]
    ring
  rw [he]
  by_cases hk : (q : ZMod (3 * q)) * k = 0
  · rw [if_pos hk, show c * k = 0 from hk, AddChar.map_zero_eq_one]
    ring
  · rw [if_neg hk]
    dsimp only [c]
    rw [bxm_three_characters k hk, sub_zero]

/-- Feed the primitive suffix estimate into the prefix Parseval bound. -/
theorem bxm_dft_bound (s p : ZMod (3 * q) → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k : ZMod (3 * q), (q : ZMod (3 * q)) * k ≠ 0 → ‖ZMod.dft s k‖ ≤ ε)
    (k : ZMod (3 * q)) :
    ‖ZMod.dft (bxmResidual (bxmConvolution s p)) k‖ ≤ (3 * ε) * ‖ZMod.dft p k‖ := by
  rw [bxm_dft_residual, bxm_dft_convolution]
  split
  · rw [norm_zero]
    positivity
  · rename_i hk
    rw [norm_mul, norm_mul, ← mul_assoc]
    have hthree : ‖(3 : ℂ)‖ = (3 : ℝ) := Complex.norm_ofNat 3
    rw [hthree]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs k hk) (by norm_num)) (norm_nonneg _)

end Projection
end CollatzRS20
