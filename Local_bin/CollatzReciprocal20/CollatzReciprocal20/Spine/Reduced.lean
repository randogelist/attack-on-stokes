import CollatzReciprocal20.Spine.Primitive

/-!
Cancel the ambient ternary power in the character itself. A recurrence
for actual primitive coefficients only needs the original modulus, a
possible count, and one representative of each primitive frequency.
-/

set_option maxHeartbeats 3000000

namespace CollatzRS20
open Finset

private theorem scale_character {A D a : ℕ} [NeZero A] [NeZero D]
    (ha : A = a * D) (x : ℕ) :
    ZMod.stdAddChar (↑(a * x) : ZMod A) = ZMod.stdAddChar (x : ZMod D) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  apply congrArg Complex.exp
  have hA : (A : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne A)
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne D)
  rw [div_eq_div_iff hA hD, ha, Nat.cast_mul, Nat.cast_mul]
  ring

/-- At every length and every frequency, the scaled suffix gives the
same complex coefficient as the suffix on its own ternary modulus. -/
theorem wordLaw_cancel_scale (n r i k : ℕ) :
    ZMod.dft (wordLaw n r (3^i)) (k : ZMod (3 * 3^(i+r))) =
      ZMod.dft (wordLaw n r 1) (k : ZMod (3 * 3^r)) := by
  have hm : 3 * 3^(i+r) = 3^i * (3 * 3^r) := by rw [pow_add]; ring
  rw [wordLaw_dft, wordLaw_dft]
  refine sum_congr rfl ?_
  intro w _
  rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, one_mul,
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_assoc (3^i) (wordNum w) k,
      scale_character hm]

theorem primitiveRatio_unscaled (r n i k : ℕ) :
    primitiveRatio r (n,i,k) = if 3 ∣ k then 0 else
      ‖ZMod.dft (wordLaw n r 1) (k : ZMod (3 * 3^r))‖ / 2^n := by
  dsimp only [primitiveRatio]
  rw [wordLaw_cancel_scale n r i k, ZMod.val_natCast]
  simp only [Nat.dvd_mod_iff (show 3 ∣ 3 * 3^(i+r) from ⟨3^(i+r), rfl⟩)]

theorem primitiveRatio_cancel_scale (r n i k : ℕ) :
    primitiveRatio r (n,i,k) = primitiveRatio r (n,0,k) := by
  rw [primitiveRatio_unscaled, primitiveRatio_unscaled]

theorem primitiveRatio_reduce (r n i k : ℕ) :
    primitiveRatio r (n,i,k) = primitiveRatio r (n,0,k % (3 * 3^r)) := by
  rw [primitiveRatio_unscaled, primitiveRatio_unscaled]
  simp only [Nat.dvd_mod_iff (show 3 ∣ 3 * 3^r from ⟨3^r, rfl⟩), ZMod.natCast_mod]

private theorem ratio_zero_above_length {n r : ℕ} (hn : n < r) (k : ℕ) :
    primitiveRatio r (n,0,k) = 0 := by
  have he : prefixLevel n r = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro w hw
    have hc : wordOnes w = r := (mem_filter.mp hw).2
    exact (not_le_of_gt hn) (hc ▸ wordOnes_le w)
  rw [primitiveRatio_unscaled, wordLaw_dft, he, sum_empty, norm_zero, zero_div, ite_self]

/-- A descent estimate just on the finite character sums of (29).
Neither side needs an ambient prefix count. -/
def ReducedStep (N : ℕ) : Prop :=
  ∃ (R : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ r > R, ∀ n ≥ r, ∀ k < 3 * 3^r, ¬ 3 ∣ k →
    ∃ s < r, r ≤ 20 * s ∧ ∃ n' k' : ℕ,
      primitiveRatio r (n,0,k) ≤
        primitiveRatio s (n',0,k') / (2 * (20 : ℝ)^N) + B / (r : ℝ)^N

theorem primitiveStep_iff_reduced (N : ℕ) : PrimitiveStep N ↔ ReducedStep N := by
  constructor
  · rintro ⟨R,B,hB,hstep⟩
    refine ⟨R,B,hB,?_⟩
    intro r hr n _ k _ _
    obtain ⟨s,hs,hsr,⟨n',i',k'⟩,hv⟩ := hstep r hr (n,0,k)
    rw [primitiveRatio_cancel_scale s n' i' k'] at hv
    exact ⟨s,hs,hsr,n',k',hv⟩
  · rintro ⟨R,B,hB,hstep⟩
    refine ⟨R+1,B,hB,?_⟩
    rintro r hr ⟨n,i,k⟩
    let j := k % (3 * 3^r)
    have hj : j < 3 * 3^r := Nat.mod_lt _ (by positivity)
    rw [primitiveRatio_reduce r n i k]
    by_cases hz : primitiveRatio r (n,0,j) = 0
    · refine ⟨r-1,by omega,by omega,(0,0,0),?_⟩
      change primitiveRatio r (n,0,j) ≤ _
      rw [hz]
      exact add_nonneg (div_nonneg (primitiveRatio_nonneg _ _) (by positivity))
        (div_nonneg hB (by positivity))
    have hn : r ≤ n := by
      by_contra! h
      exact hz (ratio_zero_above_length h j)
    have hk : ¬ 3 ∣ j := by
      intro hd
      apply hz
      rw [primitiveRatio_unscaled, if_pos hd]
    obtain ⟨s,hs,hsr,n',k',hv⟩ := hstep r (by omega) n hn j hj hk
    exact ⟨s,hs,hsr,(n',0,k'),hv⟩

theorem primitive_of_reduced {N : ℕ} (h : ReducedStep N) : PrimitiveBound N :=
  primitive_of_step ((primitiveStep_iff_reduced N).mpr h)

end CollatzRS20
