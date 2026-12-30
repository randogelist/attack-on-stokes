import CollatzDeltaOne.Positive.Cubic.Spine.Fiber
import CollatzDeltaOne.Positive.Cubic.Spine.Survive
import CollatzDeltaOne.Positive.Spine.Step

/-!
The unrestricted m bits are first in forward order. The condition on
the final n bits therefore concerns the first n inverse steps.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic
open Finset Filter CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

def keep (n : ℕ) : (m : ℕ) → Word (n+m) → Prop
  | 0, w => survives w
  | m+1, w => keep n m (Fin.tail w)

def trimmed (n m y : ℕ) : ℝ :=
  ∑ w : Word (n+m), if keep n m w then
    (if legal w y then (3:ℝ)^(wt w)/2^(n+m) else 0) else 0

def G (n : ℕ) := trimmed n (n/80)

theorem trimmed_le (n m y : ℕ) (hy : 0 < y) :
    trimmed n m y ≤ Inverse.atNode (n+m) y := by
  rw [← word_sum _ _ hy]
  unfold trimmed
  refine sum_le_sum ?_
  intro w _
  by_cases hw : keep n m w
  · rw [if_pos hw] <;> exact le_rfl
  · rw [if_neg hw]
    split <;> positivity

theorem G_period (n a y : ℕ) (he : y % 3^(clock n) = a % 3^(clock n)) :
    G n a = G n y := by
  unfold G trimmed
  refine sum_congr rfl ?_
  intro w _
  have h₀ : y ≡ a [MOD 3^(n+n/80)] := he
  have hx : y ≡ a [MOD 3^wt w] := h₀.of_dvd (pow_dvd_pow 3 (wt_le w))
  have ht : 2^(clock n) * y % 3^wt w = 2^(clock n) * a % 3^wt w :=
    hx.mul_left _
  unfold clock at ht
  have heq : legal w y ↔ legal w a := by
    unfold legal
    rw [ht]
  by_cases hy : legal w y
  · rw [if_pos (heq.mp hy), if_pos hy]
  · rw [if_neg (mt heq.mpr hy), if_neg hy]

theorem keep_count (n m : ℕ) :
    (2:ℝ)^(n+m)/2 ≤ ∑ w : Word (n+m), if keep n m w then (1:ℝ) else 0 := by
  induction m with
  | zero => exact survival n
  | succ m ih =>
    have ht (w : Word (n+m)) (b : Bool) :
        keep n (m+1) (firstBit (n+m) (b,w)) ↔ keep n m w := by
      have hh : Fin.tail (firstBit (n+m) (b,w)) = w :=
        congrArg Prod.snd ((firstBit (n+m)).symm_apply_apply (b,w))
      rw [keep, hh]
    let f : Word (n+m+1) → ℝ := fun w => if keep n (m+1) w then 1 else 0
    change (2:ℝ)^(n+m+1)/2 ≤ ∑ w, f w
    rw [pow_succ (2:ℝ) (n+m), sum_cons (n+m) f]
    unfold f
    simp only [ht, sum_add_distrib]
    linarith only [ih]

theorem mean_class (t h : ℕ) (ht : h ≤ t) (b : ℕ) :
    (∑ y ∈ range (3^t), if 2^t*y % 3^h = b % 3^h then
        (3:ℝ)^h / 2^t else 0) = (3:ℝ)^t / 2^t := by
  cases h with
  | zero =>
    simp only [pow_zero, Nat.mod_one, ↓reduceIte, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_one]
  | succ h =>
    let g : Res h → ℝ := fun z => if z = 0 then (3:ℝ)^(h+1) / 2^t else 0
    have hu := cylMean_affine t h t ht (b : Res h) g
    have hs : (∑ z, g z) = (3:ℝ)^(h+1) / 2^t := by simp [g]
    unfold cylMean at hu
    rw [hs, div_eq_iff (by positivity)] at hu
    have he (y : ℕ) : (2:Res h)^t * y - b = 0 ↔
        2^t*y % 3^(h+1) = b % 3^(h+1) := by
      rw [sub_eq_zero]
      have hcast : ((2^t*y : ℕ) : Res h) = (b : Res h) ↔ 2^t*y ≡ b [MOD 3^(h+1)] :=
        ZMod.natCast_eq_natCast_iff _ _ _
      push_cast at hcast
      exact hcast
    calc
      _ = ∑ y ∈ range (3^t), g ((2:Res h)^t * y - b) := by
        refine sum_congr rfl fun y _ => ?_
        unfold g
        by_cases hy : 2^t*y % 3^(h+1) = b % 3^(h+1)
        · rw [if_pos hy, if_pos ((he y).mpr hy)]
        · rw [if_neg hy, if_neg (mt (he y).mp hy)]
      _ = _ := by rw [hu]; field_simp <;> ring

theorem trimmed_mean (n m : ℕ) :
    (3:ℝ)^(n+m) / 2 ≤ ∑ y ∈ range (3^(n+m)), trimmed n m y := by
  unfold trimmed
  rw [sum_comm]
  calc
    _ = (2:ℝ)^(n+m) / 2 * (3^(n+m) / 2^(n+m)) := by field_simp <;> ring
    _ ≤ (∑ w : Word (n+m), if keep n m w then (1:ℝ) else 0) *
        (3^(n+m) / 2^(n+m)) := mul_le_mul_of_nonneg_right (keep_count n m) (by positivity)
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro w _
      by_cases hw : keep n m w
      · simp only [if_pos hw, one_mul]
        symm
        refine Eq.trans ?_ (mean_class (n+m) (wt w) (wt_le w) (offset w))
        refine sum_congr rfl ?_
        intro y _
        by_cases h : 2^(n+m) * y % 3^(wt w) = offset w % 3^(wt w) <;>
          simp [legal,h]
      · simp [hw]

def Smoothing : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, G n y - G (n+1) y ≤ allowance n

theorem positive_of_smoothing (hd : Smoothing) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  of_steps G G_period (fun n => trimmed_mean n (n/80))
    (fun n y hy => trimmed_le n (n/80) y hy) hd

end CollatzDeltaOne.Positive.Cubic
end
