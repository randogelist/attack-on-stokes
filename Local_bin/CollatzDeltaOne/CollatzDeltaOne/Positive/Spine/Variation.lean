import CollatzDeltaOne.Positive.Spine.Cuts
import CollatzUniformPrefixBound.Spine.Parity

/-! The signed change in the inverse mass is a translated histogram difference.
The translation and the invertible factor 2^d preserve the residue sum. -/

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def gain (d j y : ℕ) : ℝ :=
  ∑ w ∈ CollatzUniformPrefixBound.slice d j,
    ((if 2^(d+1)*y ≡ 2*offset w+3^j [MOD 3^(j+1)] then (3:ℝ) else 0) -
     (if 2^d*y ≡ offset w [MOD 3^j] then (1:ℝ) else 0))

/-- The three lifts of a class modulo q partition its indicator. -/
private theorem three_lifts (a b q : ℕ) (hq : 0 < q) :
    (if a ≡ b [MOD q] then (1:ℝ) else 0) =
      (if b ≡ a [MOD q*3] then (1:ℝ) else 0) +
      (if b ≡ a+q [MOD q*3] then (1:ℝ) else 0) +
      (if b ≡ a+q*2 [MOD q*3] then (1:ℝ) else 0) := by
  let f (s : ℕ) : ℝ := if b ≡ a+q*s [MOD q*3] then 1 else 0
  calc
    _ = ∑ s ∈ range 3, f s := by
      by_cases h : a ≡ b [MOD q]
      · let r := (b/q + 2*(a/q))%3
        have hr : r < 3 := Nat.mod_lt _ (by decide)
        have hu : b/q ≡ a/q+r [MOD 3] := by
          have hm : 3*(a/q) ≡ 0 [MOD 3] :=
            Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
          have hs := (Nat.mod_modEq (b/q + 2*(a/q)) 3).add_left (a/q)
          rw [show a/q + (b/q + 2*(a/q)) = b/q + 3*(a/q) by ring] at hs
          have ht := hm.add_left (b/q)
          rw [Nat.add_zero] at ht
          exact (hs.trans ht).symm
        have hb := (hu.mul_left' q).add_left (b%q)
        rw [Nat.mod_add_div, Nat.mul_add, ← Nat.add_assoc,
          show b%q = a%q from h.symm, Nat.mod_add_div] at hb
        have hz (s : ℕ) (hs : s ∈ range 3) (hne : s ≠ r) : f s = 0 := by
          unfold f
          apply if_neg
          intro he
          have hm := Nat.ModEq.add_left_cancel' a (he.symm.trans hb)
          exact hne ((Nat.ModEq.mul_left_cancel' (ne_of_gt hq) hm).eq_of_lt_of_lt
            (mem_range.mp hs) hr)
        rw [if_pos h, sum_eq_single_of_mem r (mem_range.mpr hr) hz]
        unfold f
        rw [if_pos hb]
      · rw [if_neg h]
        symm
        refine sum_eq_zero ?_
        intro s _
        unfold f
        apply if_neg
        intro he
        have hm : q*s ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q s)
        have ha := hm.add_left a
        rw [Nat.add_zero] at ha
        exact h ((he.of_dvd (dvd_mul_right q 3)).trans ha).symm
    _ = _ := by
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
      simp only [f, Nat.mul_zero, Nat.add_zero, Nat.mul_one]

/-- The odd extension selects the lift translated by +3^j. -/
private theorem odd_lift (a b j : ℕ) :
    2*a ≡ 2*b+3^j [MOD 3^j*3] ↔ b ≡ a+3^j [MOD 3^j*3] := by
  have hc : Nat.Coprime (3^j*3) 2 := by
    rw [← pow_succ]
    exact (show Nat.Coprime 3 2 by decide).pow_left _
  have hx : 2*(a+3^j)+3^j ≡ 2*a [MOD 3^j*3] := by
    have hm : 3^j*3 ≡ 0 [MOD 3^j*3] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    rw [show 2*(a+3^j)+3^j = 2*a + 3^j*3 by ring]
    simpa only [Nat.add_zero] using hm.add_left (2*a)
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_right_cancel' _ (h.symm.trans hx.symm))
  · intro h
    exact (((h.mul_left 2).add_right (3^j)).trans hx).symm

private theorem freq_slice (d j a : ℕ) :
    (freq d j (a : Res j) : ℝ) =
      ∑ w ∈ CollatzUniformPrefixBound.slice d j,
        if offset w ≡ a [MOD 3^j*3] then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he (w : Word d) : (offset w : Res j) = (a : Res j) ↔
      offset w ≡ a [MOD 3^j*3] := by
    rw [ZMod.natCast_eq_natCast_iff, pow_succ]
  unfold freq
  exact congrArg (fun s : Finset (Word d) => (s.card : ℝ))
    (by ext w; simp only [mem_filter, mem_univ, true_and, CollatzUniformPrefixBound.mem_slice, he])

private def gainPoint (d j y : ℕ) : Res j := ((2^d*y+3^j : ℕ) : Res j)

private theorem triple_indicator (P : Prop) [Decidable P] :
    (if P then (3:ℝ) else 0) = 3 * (if P then 1 else 0) := by
  rw [mul_ite, mul_one, mul_zero]

private theorem lift_balance (a b c : ℝ) :
    3*b - (a+b+c) = 2*b - c - a := by ring

private theorem gain_eq (d j y : ℕ) :
    gain d j y = diff j (fun z => (freq d j z : ℝ)) (gainPoint d j y) := by
  have h₁ : gainPoint d j y + 3^j = ((2^d*y+3^j*2 : ℕ) : Res j) := by
    unfold gainPoint
    push_cast
    ring
  have h₂ : gainPoint d j y + 2*3^j = ((2^d*y : ℕ) : Res j) := by
    calc
      _ = ((2^d*y+3^j*3 : ℕ) : Res j) := by
        unfold gainPoint
        push_cast
        ring
      _ = ((2^d*y+3^(j+1) : ℕ) : Res j) :=
        congrArg (fun q : ℕ => ((2^d*y+q : ℕ) : Res j)) (pow_succ (3:ℕ) j).symm
      _ = _ := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  unfold diff
  rw [h₁, h₂]
  unfold gainPoint
  simp only [freq_slice]
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  unfold gain
  refine sum_congr rfl ?_
  intro w _
  simp only [pow_succ' (2:ℕ) d, Nat.mul_assoc 2 (2^d) y, pow_succ (3:ℕ) j,
    odd_lift, three_lifts (2^d*y) (offset w) (3^j) (by positivity)]
  rw [triple_indicator]
  exact lift_balance _ _ _

theorem gain_mod (d j y : ℕ) : gain d j (y % 3^(j+1)) = gain d j y := by
  have he : gainPoint d j (y % 3^(j+1)) = gainPoint d j y :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((Nat.mod_modEq y (3^(j+1))).mul_left (2^d)).add_right (3^j))
  rw [gain_eq, gain_eq, he]

theorem gain_sum (d : ℕ) :
    (∑ j ∈ range (d+1), ∑ y ∈ range (3^(j+1)), |gain d j y|) ≤ err d := by
  unfold err
  refine sum_le_sum ?_
  intro j _
  let g (x : Res j) := |diff j (fun z => (freq d j z : ℝ)) x|
  have hi : Set.InjOn (gainPoint d j) ↑(range (3^(j+1))) := by
    intro a ha b hb he
    unfold gainPoint at he
    have hm := Nat.ModEq.add_right_cancel' (3^j)
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    have hc : Nat.Coprime (3^(j+1)) (2^d) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  calc
    _ = ∑ x ∈ (range (3^(j+1))).image (gainPoint d j), g x := by
      rw [sum_image hi]
      simp only [gain_eq, g]
    _ ≤ ∑ x : Res j, g x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

/-- Move the indicators through the scale once, independently of the
modulus and the weight of the word. -/
private theorem signed_step (s : ℝ) (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then s else 0) + (if Q then s*3 else 0) - (if P then s*2 else 0) =
      s * ((if Q then 3 else 0) - (if P then 1 else 0)) := by
  have he : (if P then s*2 else 0) = (if P then s else 0) * 2 := by
    rw [ite_mul, zero_mul]
  simp only [he, mul_sub, mul_ite, mul_zero, mul_one]
  rw [mul_two, add_sub_add_left_eq_sub]

/-- Express both terms over one denominator. -/
private theorem step_scales (d j : ℕ) :
    (3 : ℝ)^j / 2^d = (3 : ℝ)^j / 2^(d+1) * 2 ∧
    (3 : ℝ)^(j+1) / 2^(d+1) = (3 : ℝ)^j / 2^(d+1) * 3 := by
  rw [pow_succ (2 : ℝ) d, pow_succ (3 : ℝ) j]
  constructor
  · rw [← div_div, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · rw [div_mul_eq_mul_div]

/-- Prepending a bit gives one even extension and a possible odd extension.
Grouping the signed difference by the suffix weight yields the gain. -/
theorem mass_step (d y : ℕ) :
    mass (univ : Finset (Word (d+1))) y - mass (univ : Finset (Word d)) y =
      ∑ j ∈ range (d+1), (3:ℝ)^j / 2^(d+1) * gain d j y := by
  rw [mass_as_probe, mass_as_probe]
  unfold probe
  rw [CollatzUniformPrefixBound.sum_cons d, ← sum_sub_distrib]
  simp only [gain, CollatzUniformPrefixBound.slice, sum_filter, mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro w _
  have hw : wt w ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le (wt_le w))
  rw [sum_eq_single_of_mem (wt w) hw]
  · rw [if_pos (rfl : wt w = wt w)]
    have he : 2^(d+1)*y ≡ 2*offset w [MOD 3^wt w] ↔ 2^d*y ≡ offset w [MOD 3^wt w] := by
      rw [pow_succ' (2:ℕ) d, Nat.mul_assoc]
      have hc : Nat.Coprime (3^wt w) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
      exact ⟨Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one, fun h => h.mul_left 2⟩
    simp only [wt_head, offset_head, Bool.toNat_false, Bool.toNat_true,
      Nat.add_zero, Nat.mul_zero, Nat.mul_one, he]
    obtain ⟨hprev, hodd⟩ := step_scales d (wt w)
    rw [hprev, hodd]
    exact signed_step ((3:ℝ)^wt w / 2^(d+1))
      (2^d*y ≡ offset w [MOD 3^wt w])
      (2^(d+1)*y ≡ 2*offset w+3^wt w [MOD 3^(wt w+1)])
  · intro j _ hj
    rw [if_neg (Ne.symm hj)]

end CollatzDeltaOne.Positive
end
