import CollatzDeltaOne.Positive.LadderScale

/-! A shorter suffix of 2 floor(319 i /400) bits has its central
weight between 318 i /400 and 320 i /400. The normalized loss per
order is at most five. Based on Concentration in the pinned source. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def Central (i q : ℕ) : Prop := 318*i ≤ 400*q ∧ 400*q ≤ 320*i

private theorem scale_tilt {x w : ℝ} {i t r a : ℕ}
    (hx : 0 < x) (hw : 0 < w)
    (base : x^638 ≤ (199999/200000:ℝ)^400 * w^a)
    (len : x^(400*t) ≤ 10 * x^(638*i))
    (wtBound : w^(a*i) ≤ w^(400*r)) :
    x^t ≤ 10 * (199999/200000:ℝ)^i * w^r := by
  have hs : x^(638*i) ≤ ((199999/200000:ℝ)^400 * w^a)^i := by
    rw [pow_mul x]
    exact pow_le_pow_left₀ (by positivity) base i
  have hl : 0 ≤ x^t := by positivity
  have hr : 0 ≤ 10 * (199999/200000:ℝ)^i * w^r := by positivity
  apply (pow_le_pow_iff_left₀ hl hr (by decide : (400:ℕ) ≠ 0)).mp
  calc
    _ = x^(400*t) := by rw [← pow_mul, Nat.mul_comm t 400]
    _ ≤ 10 * x^(638*i) := len
    _ ≤ 10^400 * ((199999/200000:ℝ)^400 * w^a)^i :=
      mul_le_mul (by norm_num) hs (by positivity) (by norm_num)
    _ = 10^400 * (((199999/200000:ℝ)^i)^400 * w^(a*i)) := by
      rw [mul_pow, ← pow_mul (199999/200000:ℝ) 400 i, Nat.mul_comm 400 i,
        pow_mul (199999/200000:ℝ) i 400, pow_mul w a i]
    _ ≤ 10^400 * (((199999/200000:ℝ)^i)^400 * w^(400*r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wtBound (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, ← pow_mul w r 400, Nat.mul_comm 400 r, mul_assoc]

private theorem lower_tilt {i n r : ℕ} (hn : n = 319*i/400) (hr : 400*r < 318*i) :
    ((1 + 199/200 : ℝ)/2)^(2*n) ≤ 10 * (199999/200000:ℝ)^i * (199/200:ℝ)^r := by
  rw [show ((1 + 199/200 : ℝ)/2) = 399/400 by norm_num]
  refine scale_tilt (a := 318) (by norm_num) (by norm_num) (by norm_num) ?_
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (399/400:ℝ)^800)
  calc
    _ = (399/400:ℝ)^(400*(2*n)+800) := by rw [pow_add]
    _ ≤ (399/400:ℝ)^(638*i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by
      have hh : (1:ℝ) ≤ 10 * (399/400:ℝ)^800 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hh
        (by positivity : 0 ≤ (399/400:ℝ)^(638*i))
      rw [mul_one] at hm
      exact hm.trans_eq (by ring)

private theorem upper_tilt {i t r : ℕ} (ht : 400*t ≤ 638*i+400) (hr : 320*i ≤ 400*r) :
    ((1 + 201/200 : ℝ)/2)^t ≤ 10 * (199999/200000:ℝ)^i * (201/200:ℝ)^r := by
  rw [show ((1 + 201/200 : ℝ)/2) = 401/400 by norm_num]
  refine scale_tilt (a := 320) (by norm_num) (by norm_num) (by norm_num) ?_
    (pow_le_pow_right₀ (by norm_num) hr)
  calc
    _ ≤ (401/400:ℝ)^(638*i+400) := pow_le_pow_right₀ (by norm_num) ht
    _ ≤ _ := by
      rw [pow_add, mul_comm (10:ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

/-- Charge all words in a specified set against a single tilted sum. -/
private theorem tilt_set {t i : ℕ} (S : Finset (Word t)) {w : ℝ} (hw : 0 < w)
    (hS : ∀ u ∈ S, ((1+w)/2)^t ≤ 10 * (199999/200000:ℝ)^i * w^wt u) :
    (S.card : ℝ) ≤ 10 * (199999/200000:ℝ)^i * 2^t := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((1+w)/2)^t)
  calc
    _ = ∑ _u ∈ S, ((1+w)/2)^t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, 10 * (199999/200000:ℝ)^i * w^wt u := sum_le_sum hS
    _ ≤ 10 * (199999/200000:ℝ)^i * (1+w)^t := by
      rw [← mul_sum, ← weight_moment t w]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (f := fun u : Word t => w^wt u)
          (subset_univ S) (fun _ _ _ => by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_assoc (10 * (199999/200000:ℝ)^i), ← mul_pow,
        show 2 * ((1+w)/2) = 1+w by ring]

theorem tail_card {i n : ℕ} (hn : n = 319*i/400) :
    ((univ.filter fun w : Word (2*n) => ¬Central i (wt w)).card:ℝ) ≤
      20 * (199999/200000:ℝ)^i * 4^n := by
  let L := univ.filter fun w : Word (2*n) => 400 * wt w < 318*i
  let U := univ.filter fun w : Word (2*n) => 320*i < 400 * wt w
  have hl : (L.card:ℝ) ≤ 10 * (199999/200000:ℝ)^i * 2^(2*n) := by
    refine tilt_set L (by norm_num : (0:ℝ) < 199/200) ?_
    exact fun w hw => lower_tilt hn (mem_filter.mp hw).2
  have hu : (U.card:ℝ) ≤ 10 * (199999/200000:ℝ)^i * 2^(2*n) := by
    refine tilt_set U (by norm_num : (0:ℝ) < 201/200) ?_
    intro w hw
    have hh : 320*i < 400*wt w := (mem_filter.mp hw).2
    exact upper_tilt (by omega) hh.le
  have hsub : (univ.filter fun w : Word (2*n) => ¬Central i (wt w)) ⊆ L ∪ U := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Central at h
    simp only [L, U, mem_union, mem_filter, mem_univ, true_and]
    omega
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le L U))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hl hu).trans_eq ?_
  rw [pow_mul (2:ℝ) 2 n, show (2:ℝ)^2 = 4 by norm_num]
  ring

theorem short_tail {i n : ℕ} (hn : n = 319*i/400) (h : ℕ) (z : Res h)
    (t j : ℕ) (ht : t < 2*n+2) :
    coeff h z t i j ≤ 10 * (199999/200000:ℝ)^i := by
  rw [coeff, div_le_iff₀ (by positivity), sMass_ft_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one]
  refine tilt_set (CollatzUniformPrefixBound.slice t i) (by norm_num : (0:ℝ) < 201/200) ?_
  intro w hw
  have he := (mem_slice w).mp hw
  exact upper_tilt (by omega) (by omega)


def tailCost (k : ℕ) := 20 * Effective.geom k (199999/200000)

theorem tail_bound (k : ℕ) :
    0 ≤ tailCost k ∧ ∀ i n : ℕ, n=319*i/400 →
      (((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Central i (wt w)).card:ℝ)
        ≤ tailCost k * (4:ℝ)^n) ∧
      (∀ h : ℕ, ∀ z : Res h, ∀ t j : ℕ, t < 2*n+2 →
        ((i:ℝ)+1)^k * coeff h z t i j ≤ tailCost k) := by
  obtain ⟨hA,hcost⟩ := Effective.geom_bound k (by norm_num : (0:ℝ) < 199999/200000) (by norm_num)
  unfold tailCost
  generalize Effective.geom k (199999/200000) = A at hA hcost ⊢
  refine ⟨by positivity, ?_⟩
  intro i n hn
  constructor
  · calc
      _ ≤ ((i:ℝ)+1)^k * (20 * (199999/200000:ℝ)^i * 4^n) :=
        mul_le_mul_of_nonneg_left (tail_card hn) (by positivity)
      _ = 20 * (((i:ℝ)+1)^k * (199999/200000:ℝ)^i) * 4^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcost i) (by norm_num)) (by positivity)
  · intro h z t j ht
    calc
      _ ≤ ((i:ℝ)+1)^k * (10 * (199999/200000:ℝ)^i) :=
        mul_le_mul_of_nonneg_left (short_tail hn h z t j ht) (by positivity)
      _ = 10 * (((i:ℝ)+1)^k * (199999/200000:ℝ)^i) := by ring
      _ ≤ 10*A := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
      _ ≤ 20*A := mul_le_mul_of_nonneg_right (by norm_num) hA

private theorem remainder_bound {k i h j : ℕ} {z : Res h} {C : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Central i s) :
    ((i:ℝ)+1)^k * coeff h z t (i-s) (j+s) ≤ (5:ℝ)^k * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 5 * (((i-s:ℕ):ℝ)+1) := by
    exact_mod_cast (show i+1 ≤ 5*(i-s+1) by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) (by positivity)

theorem induct_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 2048*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (hc : ((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Central i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      (5:ℝ)^k * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ (2047/2048) * 4^n) :
    ((i:ℝ)+1)^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Central i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := ((i:ℝ)+1)^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * ((2047/2048) * 4^n) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Central i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * (5^k * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := remainder_bound (z := z) t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * (5^k*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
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

#print axioms tail_bound
#print axioms induct_step

end CollatzDeltaOne.Positive.Sharp.Energy
end
