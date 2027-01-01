import CollatzDeltaOne.Positive.Windows.Quadratic.Moments

/-!
At a fixed weight the low d bits of the offset determine a word of
length d. Its slice therefore transforms as the indicator of a set
of residues, with counting measure.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def model (d : ℕ) (u : ZMod (2^d)) (k : ℕ) : ℂ :=
  ∑ w ∈ slice d k, ZMod.stdAddChar (u * (offset w : ZMod (2^d)))

private theorem offset_mod_injective {d : ℕ} (u v : Word d)
    (hw : wt u = wt v) (ho : offset u ≡ offset v [MOD 2^d]) : u = v := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    obtain ⟨⟨b,x⟩,rfl⟩ := (firstBit d).surjective u
    obtain ⟨⟨c,y⟩,rfl⟩ := (firstBit d).surjective v
    rw [wt_head, wt_head] at hw
    rw [offset_head, offset_head] at ho
    have odd3 (j : ℕ) : (3^j : ℕ) % 2 = 1 := by
      induction j with
      | zero => decide
      | succ j ih' => rw [pow_succ]; omega
    have hbc : b = c := by
      have hh := ho.of_dvd (show 2 ∣ (2:ℕ)^(d+1) by rw [pow_succ]; exact dvd_mul_left _ _)
      unfold Nat.ModEq at hh
      have hx := odd3 (wt x)
      have hy := odd3 (wt y)
      cases b <;> cases c <;>
        simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one] at hh <;>
        first | rfl | omega
    subst c
    have hs : wt x = wt y := Nat.add_right_cancel hw
    rw [hs, pow_succ' (2:ℕ) d] at ho
    have ht := Nat.ModEq.add_right_cancel' (3^wt y * b.toNat) ho
    have he : offset x ≡ offset y [MOD 2^d] :=
      Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) ht
    rw [ih x y hs he]

/-- Each weight slice contributes at most one word at each dyadic residue. -/
theorem parseval (d k : ℕ) :
    (∑ u : ZMod (2^d), ‖model d u k‖^2) ≤ (2:ℝ)^d * ((slice d k).card : ℝ) := by
  let f : Word d → ZMod (2^d) := fun w => (offset w : ZMod (2^d))
  have hf : Set.InjOn f ↑(slice d k) := by
    intro w hw v hv he
    apply offset_mod_injective w v (((mem_slice w).mp hw).trans ((mem_slice v).mp hv).symm)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  let S := (slice d k).image f
  let g : ZMod (2^d) → ℝ := fun x => if x ∈ S then 1 else 0
  have hs : (univ.filter fun x => x ∈ S) = S := by
    ext x
    simp
  have hm (u : ZMod (2^d)) : cyclicFT g u = model d u k := by
    unfold cyclicFT
    calc
      _ = ∑ x : ZMod (2^d), if x ∈ S then ZMod.stdAddChar (u*x) else 0 := by
        refine sum_congr rfl ?_
        intro x _
        by_cases hx : x ∈ S <;> simp [g, hx]
      _ = ∑ x ∈ S, ZMod.stdAddChar (u*x) := by rw [← sum_filter, hs]
      _ = _ := by
        unfold S
        rw [sum_image hf] <;> rfl
  have hg : (∑ x, g x ^ 2) = ((slice d k).card : ℝ) := by
    calc
      _ = ∑ x : ZMod (2^d), if x ∈ S then (1:ℝ) else 0 := by
        refine sum_congr rfl ?_
        intro x _
        by_cases hx : x ∈ S <;> simp [g, hx]
      _ = _ := by
        rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one]
        unfold S
        rw [card_image_of_injOn hf]
  apply le_of_eq
  simp_rw [← hm]
  rw [cyclicFT_parseval, hg, Nat.cast_pow, Nat.cast_ofNat]

/-- Summing the weight slices counts every binary word exactly once. -/
theorem total_card (d : ℕ) :
    (∑ k ∈ range (d+1), ((slice d k).card : ℝ)) = (2:ℝ)^d := by
  calc
    _ = ∑ k ∈ range (d+1), ∑ w : Word d, if wt w = k then (1:ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro k _
      unfold CollatzUniformPrefixBound.slice
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ _w : Word d, (1:ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro w _
      have hw : wt w ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le (wt_le w))
      rw [sum_ite_eq_of_mem (range (d+1)) (wt w) _ hw]
    _ = _ := by simp [Word, Fintype.card_fun]

end CollatzDeltaOne.Positive.Windows.Dyadic
end
