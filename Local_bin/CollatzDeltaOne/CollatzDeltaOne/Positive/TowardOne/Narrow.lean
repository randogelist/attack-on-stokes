import CollatzDeltaOne.Positive.TowardOne.Average

/-!
Limit the exposed weight to [203i/255,205i/255]. The two tilts differ
from unity by one percent. The extra cost of the exceptions is fixed,
so only one percent of the inductive budget has to be reserved for it.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Narrow
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 550

def exceptionCost (k : ℕ) : ℝ := 20 * geom k (99999/100000)

def Regular (i q : ℕ) : Prop := 203*i ≤ 255*q ∧ 255*q ≤ 205*i

private theorem scale_tilt {x w : ℝ} {i t r a : ℕ}
    (hx : 0 < x) (hw : 0 < w)
    (base : x^408 ≤ (99999/100000:ℝ)^255 * w^a)
    (len : x^(255*t) ≤ 100 * x^(408*i))
    (wtBound : w^(a*i) ≤ w^(255*r)) :
    x^t ≤ 10 * (99999/100000:ℝ)^i * w^r := by
  have hs : x^(408*i) ≤ ((99999/100000:ℝ)^255 * w^a)^i := by
    rw [pow_mul x]
    exact pow_le_pow_left₀ (by positivity) base i
  have hl : 0 ≤ x^t := by positivity
  have hr : 0 ≤ 10 * (99999/100000:ℝ)^i * w^r := by positivity
  apply (pow_le_pow_iff_left₀ hl hr (by decide : (255:ℕ) ≠ 0)).mp
  calc
    _ = x^(255*t) := by rw [← pow_mul, Nat.mul_comm t 255]
    _ ≤ 100 * x^(408*i) := len
    _ ≤ 10^255 * ((99999/100000:ℝ)^255 * w^a)^i :=
      mul_le_mul (by norm_num) hs (by positivity) (by norm_num)
    _ = 10^255 * (((99999/100000:ℝ)^i)^255 * w^(a*i)) := by
      rw [mul_pow, ← pow_mul (99999/100000:ℝ) 255 i, Nat.mul_comm 255 i,
        pow_mul (99999/100000:ℝ) i 255, pow_mul w a i]
    _ ≤ 10^255 * (((99999/100000:ℝ)^i)^255 * w^(255*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wtBound (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul w r 255, Nat.mul_comm 255 r, mul_assoc]

private theorem lower_tilt {i n r : ℕ} (hn : n = 4*i/5) (hr : 255*r < 203*i) :
    ((1 + 99/100 : ℝ)/2)^(2*n) ≤ 10 * (99999/100000:ℝ)^i * (99/100:ℝ)^r := by
  rw [show ((1 + 99/100 : ℝ)/2) = 199/200 by norm_num]
  refine scale_tilt (a := 203) (by norm_num) (by norm_num) (by norm_num) ?_
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (199/200:ℝ)^510)
  calc
    _ = (199/200:ℝ)^(255*(2*n)+510) := by rw [pow_add]
    _ ≤ (199/200:ℝ)^(408*i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by
      have hh : (1:ℝ) ≤ 100 * (199/200:ℝ)^510 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ (199/200:ℝ)^(408*i))
      rw [mul_one] at hm
      exact hm.trans_eq (by ring)

private theorem upper_tilt {i t r : ℕ} (ht : 255*t ≤ 408*i+255) (hr : 205*i ≤ 255*r) :
    ((1 + 101/100 : ℝ)/2)^t ≤ 10 * (99999/100000:ℝ)^i * (101/100:ℝ)^r := by
  rw [show ((1 + 101/100 : ℝ)/2) = 201/200 by norm_num]
  refine scale_tilt (a := 205) (by norm_num) (by norm_num) (by norm_num) ?_
    (pow_le_pow_right₀ (by norm_num) hr)
  calc
    _ ≤ (201/200:ℝ)^(408*i+255) := pow_le_pow_right₀ (by norm_num) ht
    _ ≤ _ := by
      rw [pow_add, mul_comm (100:ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

/-- Charge all words in a specified set against a single tilted sum. -/
private theorem tilt_set {t i : ℕ} (S : Finset (Word t)) {w : ℝ} (hw : 0 < w)
    (hS : ∀ u ∈ S, ((1+w)/2)^t ≤ 10 * (99999/100000:ℝ)^i * w^wt u) :
    (S.card : ℝ) ≤ 10 * (99999/100000:ℝ)^i * 2^t := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((1+w)/2)^t)
  calc
    _ = ∑ _u ∈ S, ((1+w)/2)^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, 10 * (99999/100000:ℝ)^i * w^wt u := sum_le_sum hS
    _ ≤ 10 * (99999/100000:ℝ)^i * (1+w)^t := by
      rw [← mul_sum, ← weight_moment t w]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f := fun u : Word t => w^wt u)
          (subset_univ S) (fun _ _ _ => by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_assoc (10 * (99999/100000:ℝ)^i), ← mul_pow,
        show 2 * ((1+w)/2) = 1+w by ring]

theorem irregular_card {i n : ℕ} (hn : n = 4*i/5) :
    ((univ.filter fun w : Word (2*n) => ¬Regular i (wt w)).card:ℝ) ≤
      20 * (99999/100000:ℝ)^i * 4^n := by
  let L := univ.filter fun w : Word (2*n) => 255 * wt w < 203*i
  let U := univ.filter fun w : Word (2*n) => 205*i < 255 * wt w
  have hl : (L.card:ℝ) ≤ 10 * (99999/100000:ℝ)^i * 2^(2*n) := by
    refine tilt_set L (by norm_num : (0:ℝ) < 99/100) ?_
    exact fun w hw => lower_tilt hn (mem_filter.mp hw).2
  have hu : (U.card:ℝ) ≤ 10 * (99999/100000:ℝ)^i * 2^(2*n) := by
    refine tilt_set U (by norm_num : (0:ℝ) < 101/100) ?_
    intro w hw
    have hh : 205*i < 255*wt w := (mem_filter.mp hw).2
    exact upper_tilt (by omega) hh.le
  have hsub : (univ.filter fun w : Word (2*n) => ¬Regular i (wt w)) ⊆ L ∪ U := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Regular at h
    simp only [L, U, mem_union, mem_filter, mem_univ, true_and]
    omega
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le L U))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hl hu).trans_eq ?_
  rw [pow_mul (2:ℝ) 2 n, show (2:ℝ)^2 = 4 by norm_num]
  ring

private theorem outside_bound (k : ℕ) :
    0 ≤ exceptionCost k ∧ ∀ i n : ℕ, n=4*i/5 →
      (((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Regular i (wt w)).card:ℝ)
        ≤ exceptionCost k * (4:ℝ)^n) ∧
      (∀ h : ℕ, ∀ z : Res h, ∀ t j : ℕ, t < 2*n+2 →
        ((i:ℝ)+1)^k * coeff h z t i j ≤ exceptionCost k) := by
  obtain ⟨hA,hcost⟩ := geom_bound k (by norm_num : (0:ℝ) < 99999/100000) (by norm_num)
  unfold exceptionCost
  generalize geom k (99999/100000) = A at hA hcost ⊢
  refine ⟨by positivity, ?_⟩
  intro i n hn
  constructor
  · calc
      _ ≤ ((i:ℝ)+1)^k * (20 * (99999/100000:ℝ)^i * 4^n) :=
        mul_le_mul_of_nonneg_left (irregular_card hn) (by positivity)
      _ = 20 * (((i:ℝ)+1)^k * (99999/100000:ℝ)^i) * 4^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcost i) (by norm_num)) (by positivity)
  · intro h z t j ht
    have hq : (999/1000:ℝ)^i ≤ (99999/100000)^i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) i
    calc
      _ ≤ ((i:ℝ)+1)^k * (10 * (99999/100000:ℝ)^i) :=
        mul_le_mul_of_nonneg_left ((short_coeff (i := i) (n := 9*i/10) rfl h z t j (by omega)).trans
          (mul_le_mul_of_nonneg_left hq (by norm_num))) (by positivity)
      _ = 10 * (((i:ℝ)+1)^k * (99999/100000:ℝ)^i) := by ring
      _ ≤ 10*A := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
      _ ≤ 20*A := mul_le_mul_of_nonneg_right (by norm_num) hA

private theorem residual {k i h j : ℕ} {z : Res h} {C : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Regular i s) :
    ((i:ℝ)+1)^k * coeff h z t (i-s) (j+s) ≤ (51/10:ℝ)^k * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 51/10 * (((i-s:ℕ):ℝ)+1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (i+1)*10 ≤ 51*(i-s+1) by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) (by positivity)

private theorem inductive_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 100*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (hc : ((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Regular i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      (51/10:ℝ)^k * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ 4^n * (99/100)) :
    ((i:ℝ)+1)^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Regular i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := ((i:ℝ)+1)^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * (4^n * (99/100)) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Regular i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * ((51/10)^k * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := residual (z := z) t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * ((51/10)^k*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
      _ = _ := by ring
  have he : A * (∑ w ∈ univ.filter (fun w => ¬ G w), F w) ≤ B * 4^n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) hc
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬ G w), (1:ℝ) :=
        sum_le_sum fun w _ => (mul_le_of_le_one_right
          (prodDamp_nonneg h z (t+2*n) j w) (coeff_le_one h z t (i-wt w) (j+wt w))).trans
            (prodDamp_le_one h z (t+2*n) j w)
      _ = _ := by simp [G]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_paths h z t i j n) hA).trans ?_
  change A * (∑ w, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not univ G F, mul_add]
  refine (add_le_add hh he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ 4^n)]

/-- Use any proved attenuation estimate at the indicated starting depth. -/
theorem coeff_early (k R : ℕ) (hR : 1 ≤ R)
    (hd :
    ∀ i n h : ℕ, R ≤ i → n = 4*i/5 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (51/10:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * (99/100)) : 0 ≤ (((R:ℝ)+1)^k + 100 * exceptionCost k) ∧
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^k * coeff h z t i j ≤ (((R:ℝ)+1)^k + 100 * exceptionCost k) := by
  obtain ⟨hB,hc⟩ := outside_bound k
  generalize exceptionCost k = B at hB hc ⊢
  let C := ((R:ℝ)+1)^k + 100*B
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : 100*B ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨hC,?_⟩
  intro h z hz t i j hij
  change ((i:ℝ)+1)^k * coeff h z t i j ≤ C
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 4*i/5
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := k) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ)+1 :=
        add_le_add (Nat.cast_le.mpr (by omega : i ≤ R)) le_rfl
      exact (mul_le_of_le_one_right (by positivity) (coeff_le_one h z t i j)).trans
        ((pow_le_pow_left₀ (by positivity) hsmall k).trans (le_add_of_nonneg_right (by positivity)))

def priceTen (R : ℕ) : ℝ := ((R:ℝ)+1)^10 + 100 * exceptionCost 10

def totalTen (R : ℕ) : ℝ :=
  (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*(3^48+1) * priceTen R)

theorem histogram {R : ℕ} (hR : 1 ≤ R)
    (att : ∀ i n h : ℕ, R ≤ i → n = 4*i/5 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)),
        (∀ w ∈ S, wt w ≤ i) →
        (51/10:ℝ)^10 * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n * (99/100)) :
    0 ≤ totalTen R ∧ ∀ t : ℕ, 1 ≤ t →
      (t:ℝ)^8 * err t ≤ totalTen R * (2:ℝ)^t := by
  refine Square.joint_sharp_from 8 (priceTen R) ?_
  exact coeff_early 10 R hR att

private def slope : ℝ := rateScale * (128:ℝ)^10 * (3*(3^48+1))

private def fixedCost : ℝ :=
  rateScale * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*(3^48+1) * (100 * exceptionCost 10)) +
  rateScale * geom 8 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^550 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^238 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  norm_num [fixedCost, slope, rateScale, exceptionCost, geom, e₁₀, e₈]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^550 ≤ (R:ℝ)^10) :
    rateScale * totalTen R + rateScale * geom 8 (99/100) ≤
      25 * (2:ℝ)^238 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope rateScale; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost totalTen priceTen
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 550 ≤ n*10)
    (he : 238 + n*10 ≤ d*6) :
    rateScale * totalTen (2^n) + rateScale * geom 8 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^6 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^550 ≤ (((2^n:ℕ):ℝ))^10 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 10,
    ← pow_mul (2:ℝ) d 6, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

end CollatzDeltaOne.Positive.TowardOne.Narrow
end
