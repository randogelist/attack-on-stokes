import CollatzUniformPrefixBound.Spine.Pair
import CollatzUniformPrefixBound.Spine.Tails

/-!
For n = floor(9i/10), the binomial weight of 2n fair bits falls outside
[17i/20,19i/20] with exponentially small probability. The same upper
tilt bounds the exact-weight event at lengths below 2n+2.
-/

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Typical (i q : ℕ) : Prop := 17*i ≤ 20*q ∧ 20*q ≤ 19*i

private theorem scale_tilt {x w : ℝ} {i t r a : ℕ}
    (hx : 0 < x) (hw : 0 < w)
    (base : x^36 ≤ (999/1000:ℝ)^20 * w^a)
    (len : x^(20*t) ≤ 10 * x^(36*i))
    (wtBound : w^(a*i) ≤ w^(20*r)) :
    x^t ≤ 10 * (999/1000:ℝ)^i * w^r := by
  have hs : x^(36*i) ≤ ((999/1000:ℝ)^20 * w^a)^i := by
    rw [pow_mul x]
    exact pow_le_pow_left₀ (by positivity) base i
  have hten : (10 : ℝ) ≤ 10^20 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : (1 : ℕ) ≤ 20))
  have hl : 0 ≤ x^t := by positivity
  have hr : 0 ≤ 10 * (999/1000:ℝ)^i * w^r := by positivity
  apply (pow_le_pow_iff_left₀ hl hr (by decide : (20:ℕ) ≠ 0)).mp
  calc
    _ = x^(20*t) := by rw [← pow_mul, Nat.mul_comm t 20]
    _ ≤ 10 * x^(36*i) := len
    _ ≤ 10^20 * ((999/1000:ℝ)^20 * w^a)^i :=
      mul_le_mul hten hs (by positivity) (by positivity)
    _ = 10^20 * (((999/1000:ℝ)^i)^20 * w^(a*i)) := by
      rw [mul_pow, ← pow_mul (999/1000:ℝ) 20 i, Nat.mul_comm 20 i,
        pow_mul (999/1000:ℝ) i 20, pow_mul w a i]
    _ ≤ 10^20 * (((999/1000:ℝ)^i)^20 * w^(20*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wtBound (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul w r 20, Nat.mul_comm 20 r, mul_assoc]

private theorem lower_tilt {i n r : ℕ} (hn : n = 9*i/10) (hr : 20*r < 17*i) :
    ((1 + 9/10 : ℝ)/2)^(2*n) ≤ 10 * (999/1000:ℝ)^i * (9/10:ℝ)^r := by
  rw [show ((1 + 9/10 : ℝ)/2) = 19/20 by norm_num]
  refine scale_tilt (a := 17) (by norm_num) (by norm_num) TiltBounds.lower_rate ?_
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (19/20:ℝ)^40)
  calc
    _ = (19/20:ℝ)^(20*(2*n)+40) := by rw [pow_add]
    _ ≤ (19/20:ℝ)^(36*i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by
      have hh := TiltBounds.lower_length
      have hm := mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ (19/20:ℝ)^(36*i))
      rw [mul_one] at hm
      exact hm.trans_eq (by ac_rfl)

private theorem upper_tilt {i t r : ℕ} (ht : 20*t ≤ 36*i+20) (hr : 19*i ≤ 20*r) :
    ((1 + 11/10 : ℝ)/2)^t ≤ 10 * (999/1000:ℝ)^i * (11/10:ℝ)^r := by
  rw [show ((1 + 11/10 : ℝ)/2) = 21/20 by norm_num]
  refine scale_tilt (a := 19) (by norm_num) (by norm_num) TiltBounds.upper_rate ?_
    (pow_le_pow_right₀ (by norm_num) hr)
  calc
    _ ≤ (21/20:ℝ)^(36*i+20) := pow_le_pow_right₀ (by norm_num) ht
    _ ≤ _ := by
      rw [pow_add, mul_comm (10:ℝ)]
      exact mul_le_mul_of_nonneg_left TiltBounds.upper_length (by positivity)

/-- Charge all words in a specified set against a single tilted sum. -/
private theorem tilt_set {t i : ℕ} (S : Finset (Word t)) {w : ℝ} (hw : 0 < w)
    (hS : ∀ u ∈ S, ((1+w)/2)^t ≤ 10 * (999/1000:ℝ)^i * w^wt u) :
    (S.card : ℝ) ≤ 10 * (999/1000:ℝ)^i * 2^t := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((1+w)/2)^t)
  calc
    _ = ∑ _u ∈ S, ((1+w)/2)^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, 10 * (999/1000:ℝ)^i * w^wt u := sum_le_sum hS
    _ ≤ 10 * (999/1000:ℝ)^i * (1+w)^t := by
      rw [← mul_sum, ← weight_moment t w]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f := fun u : Word t => w^wt u)
          (subset_univ S) (fun _ _ _ => by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_assoc (10 * (999/1000:ℝ)^i), ← mul_pow,
        show 2 * ((1+w)/2) = 1+w by ring]

theorem atypical_card {i n : ℕ} (hn : n = 9*i/10) :
    ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ) ≤
      20 * (999/1000:ℝ)^i * 4^n := by
  let L := univ.filter fun w : Word (2*n) => 20 * wt w < 17*i
  let U := univ.filter fun w : Word (2*n) => 19*i < 20 * wt w
  have hl : (L.card:ℝ) ≤ 10 * (999/1000:ℝ)^i * 2^(2*n) := by
    refine tilt_set L (by norm_num : (0:ℝ) < 9/10) ?_
    exact fun w hw => lower_tilt hn (mem_filter.mp hw).2
  have hu : (U.card:ℝ) ≤ 10 * (999/1000:ℝ)^i * 2^(2*n) := by
    refine tilt_set U (by norm_num : (0:ℝ) < 11/10) ?_
    intro w hw
    have hh : 19*i < 20*wt w := (mem_filter.mp hw).2
    exact upper_tilt (by omega) hh.le
  have hsub : (univ.filter fun w : Word (2*n) => ¬Typical i (wt w)) ⊆ L ∪ U := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Typical at h
    simp only [L, U, mem_union, mem_filter, mem_univ, true_and]
    omega
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le L U))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hl hu).trans_eq ?_
  rw [pow_mul (2:ℝ) 2 n, show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem short_coeff {i n : ℕ} (hn : n = 9*i/10) (h : ℕ) (z : Res h)
    (t j : ℕ) (ht : t < 2*n+2) :
    coeff h z t i j ≤ 10 * (999/1000:ℝ)^i := by
  rw [coeff, div_le_iff₀ (by positivity), sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
  refine tilt_set (slice t i) (by norm_num : (0:ℝ) < 11/10) ?_
  intro w hw
  have he := (mem_slice w).mp hw
  exact upper_tilt (by omega) (by omega)

theorem concentration (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i n : ℕ, n=9*i/10 →
      (((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n) ∧
      (∀ h : ℕ, ∀ z : Res h, ∀ t j : ℕ, t < 2*n+2 →
        ((i:ℝ)+1)^k * coeff h z t i j ≤ B) := by
  obtain ⟨A,hA,hcost⟩ := geom_cost k (by norm_num : (0:ℝ) < 999/1000) (by norm_num)
  refine ⟨20*A, by positivity, ?_⟩
  intro i n hn
  constructor
  · calc
      _ ≤ ((i:ℝ)+1)^k * (20 * (999/1000:ℝ)^i * 4^n) :=
        mul_le_mul_of_nonneg_left (atypical_card hn) (by positivity)
      _ = 20 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) * 4^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcost i) (by norm_num)) (by positivity)
  · intro h z t j ht
    calc
      _ ≤ ((i:ℝ)+1)^k * (10 * (999/1000:ℝ)^i) :=
        mul_le_mul_of_nonneg_left (short_coeff hn h z t j ht) (by positivity)
      _ = 10 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) := by ring
      _ ≤ 10*A := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
      _ ≤ 20*A := mul_le_mul_of_nonneg_right (by norm_num) hA

end CollatzUniformPrefixBound
end
