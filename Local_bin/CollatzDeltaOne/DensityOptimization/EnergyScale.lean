import CollatzDeltaOne.Positive.EnergyWords

/-! Scale cost for the weighted carry count. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

open ConditionalClosure.Reciprocal20

structure Adequate (K e U : ℕ) : Prop where
  size : K ≤ 1023
  precision : e ≤ 60
  minimum : 400 ≤ U
  beats : 114*(8*K+20+2*e)+880 ≤ 103*U

def eps (e : ℕ) : ℝ := 1/2^e
def amount (K r : ℕ) : ℝ := (16:ℝ)^K*(8/7:ℝ)^span r

private theorem scale_binary {r K e U : ℕ} (hs : Adequate K e U)
    (hu : U ≤ Nat.log 2 r) (hz : 0 < r) :
    (2:ℝ)^20 * (amount K r)^2 * 2^(e*2) ≤ (r:ℝ) := by
  let m := Nat.log 2 r
  have hc : 114*(8*K+20+2*e)+880 ≤ 103*m := hs.beats.trans (Nat.mul_le_mul_left _ hu)
  have he : 20*57 + (4*K)*(2*57) + 11*(span r*2) + (e*2)*57 ≤ m*57 := by
    unfold span
    unfold m at *
    omega
  have hb : (8/7:ℝ)^(span r*(2*57)) ≤ (2:ℝ)^(11*(span r*2)) := by
    rw [show span r*(2*57) = 57*(span r*2) by ring, pow_mul _ 57, pow_mul (2:ℝ) 11]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (8/7:ℝ)^57 ≤ 2^11) _
  refine le_trans ?_ (show (2:ℝ)^m ≤ (r:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hz.ne')
  apply (pow_le_pow_iff_left₀ (by unfold amount; positivity) (by positivity)
    (by decide : (57:ℕ) ≠ 0)).mp
  unfold amount
  rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem log_bound (m : ℕ) (hm : 130 ≤ m) :
    1000 * (m+1) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact le_trans (by norm_num : 1000 * (130+1) ≤ (2:ℕ)^28)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 28 ≤ 130))
  | succ m _ ih =>
    rw [pow_succ]
    omega

private theorem geometric_term {r L : ℕ} (hL : 2^110 ≤ L)
    (hl : (r:ℝ)+1 ≤ 1048576*((L:ℝ)+1)) :
    ((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L ≤ eps 60 := by
  have hm := (Effective.geom_bound 2 (by norm_num : (0:ℝ) < 121/128)
    (by norm_num)).2 L
  have hc : 1048576*(3/2)*Effective.geom 2 (121/128) ≤ eps 60 * 2^110 := by
    norm_num [eps, Effective.geom, expConstant, Nat.factorial]
  have hL' : (2:ℝ)^110 ≤ (L:ℝ)+1 :=
    le_trans (by exact_mod_cast hL : (2:ℝ)^110 ≤ (L:ℝ)) (le_add_of_nonneg_right zero_le_one)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L:ℝ)+1)
  calc
    _ ≤ 1048576*((L:ℝ)+1)*(3/2)*(121/128:ℝ)^L*((L:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl (by norm_num)) (by positivity)) (by positivity)
    _ = 1048576*(3/2)*(((L:ℝ)+1)^2*(121/128:ℝ)^L) := by ring
    _ ≤ 1048576*(3/2)*Effective.geom 2 (121/128) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ eps 60 * 2^110 := hc
    _ ≤ eps 60 * ((L:ℝ)+1) := mul_le_mul_of_nonneg_left hL' (by unfold eps; positivity)

private theorem graph_term {K e U r L : ℕ} (hs : Adequate K e U)
    (hr : 0 < r) (hm : U ≤ Nat.log 2 r)
    (hl : (r:ℝ)+1 ≤ 1048576*((L:ℝ)+1)) :
    amount K r / Real.sqrt ((L:ℝ)+1) ≤ eps e := by
  have ep : 0 < eps e := by unfold eps; positivity
  have hb : 1048576 * (amount K r)^2 ≤ (eps e)^2 * (r:ℝ) := by
    rw [eps, div_pow, one_pow, ← pow_mul, one_div, inv_mul_eq_div,
      le_div_iff₀ (by positivity), show (1048576:ℝ) = 2^20 by norm_num]
    exact scale_binary hs hm hr
  rw [div_le_iff₀ (by positivity)]
  have hh : (amount K r)^2 ≤ (eps e * Real.sqrt ((L:ℝ)+1))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (by norm_num : 0 < (1048576:ℝ))
    calc
      _ ≤ (eps e)^2 * (r:ℝ) := hb
      _ ≤ (eps e)^2 * (1048576*((L:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans hl)
          (by positivity)
      _ = _ := mul_left_comm _ _ _
  exact le_of_sq_le_sq hh (by positivity)

theorem scale_bound {K e U : ℕ} (hs : Adequate K e U) : ∀ r : ℕ, 2^U ≤ r →
    10000 ≤ r ∧ 1000*(span r) ≤ r ∧ 1 ≤ r/(1000*(K+1)) ∧
    ((K+1:ℕ):ℝ)*expense r K (r/(1000*(K+1))) (span r) ≤ ((K:ℝ)+1) * (2*eps e + 1/2^60) := by
  intro r hr
  let L := r / (1000*(K+1))
  have hd : 1000*(K+1) ≤ 1048576 := by have := hs.size; omega
  have hp : (2:ℕ)^130 ≤ r := (Nat.pow_le_pow_right (by decide) (show 130 ≤ U by have := hs.minimum; omega)).trans hr
  have hL : 2^110 ≤ L := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1000*(K+1))).mpr
    exact (Nat.mul_le_mul_left _ hd).trans ((by norm_num : (2:ℕ)^110 * 1048576 ≤ 2^130).trans hp)
  have h1000 : 10000 ≤ r := le_trans (by norm_num : 10000 ≤ (2:ℕ)^130) hp
  have hz : 0 < r := (by decide : 0 < 10000).trans_le h1000
  have hm : U ≤ Nat.log 2 r := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hg := (log_bound _ ((show 130 ≤ U by have := hs.minimum; omega).trans hm)).trans (Nat.pow_log_le_self 2 hz.ne')
  have hl : (r:ℝ)+1 ≤ 1048576*((L:ℝ)+1) := by
    have hu : r < (L+1)*(1000*(K+1)) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 1000*(K+1))).mp (Nat.lt_succ_self L)
    have hh := hu.trans_le (Nat.mul_le_mul_left _ hd)
    rw [Nat.mul_comm] at hh
    exact_mod_cast Nat.succ_le_of_lt hh
  have ha := geometric_term hL hl
  have hb := graph_term hs hz hm hl
  have he : eps 60 ≤ eps e := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs.precision)
  have hw : span r ≤ Nat.log 2 r + 1 := by
    have := hs.minimum
    unfold span
    omega
  refine ⟨h1000, (Nat.mul_le_mul_left _ hw).trans hg,
    le_trans (by norm_num : 1 ≤ (2:ℕ)^110) hL, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add (ha.trans he) (add_le_add hb (le_refl ((1:ℝ)/2^60))))
    (by positivity : (0:ℝ) ≤ K+1)).trans ?_
  exact le_of_eq (by ring)
#print axioms scale_bound

end CollatzDeltaOne.Positive.Sharp.Energy
end
