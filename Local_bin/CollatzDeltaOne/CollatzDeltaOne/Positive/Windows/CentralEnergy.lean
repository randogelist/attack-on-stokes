import CollatzDeltaOne.Positive.Windows.Energy

/-!
For each weight j, the offset sum over words of weight j is bounded
by the sum of 3^wt over words of weight at least j. The difference
obeys the homogeneous two-term recurrence below. This gives a uniform
energy bound for each central layer.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Central
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private def balance (b j : ℕ) : ℝ :=
  ∑ w : Word b, ((if j ≤ wt w then (3:ℝ)^wt w else 0) -
    (if wt w = j then (offset w : ℝ) else 0))

private theorem balance_step (b j : ℕ) :
    balance (b+1) (j+1) = 2 * balance b (j+1) + 2 * balance b j := by
  unfold balance
  rw [CollatzUniformPrefixBound.sum_cons, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  simp only [wt_head, offset_head, Bool.toNat_false, Bool.toNat_true,
    mul_zero, mul_one, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, pow_succ, Nat.add_right_cancel_iff]
  split_ifs <;> first | omega | ring

private theorem offset_at_zero {b : ℕ} (w : Word b) (hw : wt w = 0) :
    offset w = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [wt] at hw
    have hu : wt (Fin.tail w) = 0 := by omega
    have hv : (w 0).toNat = 0 := by omega
    rw [offset, ih (Fin.tail w) hu, hv, mul_zero, mul_zero, add_zero]

private theorem balance_nonneg (b j : ℕ) : 0 ≤ balance b j := by
  have base (n i : ℕ) (hz : ∀ w : Word n, wt w = i → offset w = 0) :
      0 ≤ balance n i := by
    unfold balance
    refine sum_nonneg ?_
    intro w _
    have he : (if wt w = i then (offset w : ℝ) else 0) = 0 := by
      by_cases hw : wt w = i
      · rw [if_pos hw, hz w hw, Nat.cast_zero]
      · exact if_neg hw
    rw [he, sub_zero]
    split <;> positivity
  induction b generalizing j with
  | zero => exact base 0 j (fun _ _ => rfl)
  | succ b ih =>
    cases j with
    | zero => exact base (b+1) 0 (fun w hw => offset_at_zero w hw)
    | succ j =>
      rw [balance_step]
      exact add_nonneg (mul_nonneg (by norm_num) (ih (j+1)))
        (mul_nonneg (by norm_num) (ih j))

private theorem offset_slice_bound (b j : ℕ) :
    (∑ w ∈ slice b j, (offset w : ℝ)) ≤ (4:ℝ)^b := by
  have hb := balance_nonneg b j
  rw [balance, sum_sub_distrib] at hb
  rw [CollatzUniformPrefixBound.slice, sum_filter]
  refine (sub_nonneg.mp hb).trans ?_
  calc
    _ ≤ ∑ w : Word b, (3:ℝ)^wt w := by
      refine sum_le_sum ?_
      intro w _
      split
      · exact le_rfl
      · positivity
    _ = _ := by rw [weight_moment, show (1:ℝ)+3 = 4 by norm_num]

private theorem slice_energy {a b h j : ℕ}
    (hD : (3:ℝ)^(h+1) ≤ (2:ℝ)^b) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤ (2 * (2:ℝ)^b)^2 := by
  let S := slice b j
  let f := pMap a b h
  let D : ℕ := 3^(h+1)
  let T (x : Res h) := S.filter fun w => f w = x
  have he (x : Res h) :
      (3:ℝ)^(h+1) * pMass a b h j x ^ 2 ≤
        (3:ℝ)^(h+1) * pMass a b h j x + 2 * ∑ w ∈ T x, (offset w : ℝ) := by
    have inj : Set.InjOn (fun w : Word b => offset w / D) (↑(T x) : Set (Word b)) := by
      intro u hu v hv hd
      change u ∈ T x at hu
      change v ∈ T x at hv
      change offset u / D = offset v / D at hd
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      have hc : Nat.Coprime D (2^a) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      have ht : ((2^a * offset u : ℕ) : Res h) = ((2^a * offset v : ℕ) : Res h) := by
        push_cast
        exact hu''.trans hv''.symm
      have hm : offset u % D = offset v % D :=
        Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp ht)
      apply offset_injective u v (((mem_slice u).mp hu').trans ((mem_slice v).mp hv').symm)
      calc
        _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
        _ = offset v % D + D * (offset v / D) := by rw [hm, hd]
        _ = _ := Nat.mod_add_div _ _
    have ht := fiber_energy (D := D) (T x) inj
    have hc : (D:ℝ) = (3:ℝ)^(h+1) := by simp [D]
    rw [hc] at ht
    have hmass : pMass a b h j x = ((T x).card : ℝ) := by
      rw [pMass, massAt_card]
      apply congrArg (fun s : Finset (Word b) => (s.card : ℝ))
      ext w
      simp only [mem_filter, T, S, f]
    rw [hmass]
    exact ht
  have hf : (∑ x, ∑ w ∈ T x, (offset w : ℝ)) = ∑ w ∈ S, (offset w : ℝ) := by
    simp only [T, sum_filter]
    rw [sum_comm]
    simp
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := univ) (fun x _ => he x)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf]
  have hm : (∑ x, pMass a b h j x) = ((slice b j).card : ℝ) := by
    unfold pMass
    exact massAt_total _ _
  rw [hm]
  have hs : (4:ℝ)^b = ((2:ℝ)^b)^2 := by
    rw [← pow_mul (2:ℝ) b 2, Nat.mul_comm b 2, pow_mul (2:ℝ) 2 b]
    norm_num
  have ho : (∑ w ∈ S, (offset w : ℝ)) ≤ ((2:ℝ)^b)^2 :=
    (offset_slice_bound b j).trans_eq hs
  calc
    _ ≤ (2:ℝ)^b * 2^b + 2 * ((2:ℝ)^b)^2 :=
      add_le_add (mul_le_mul hD (slice_bound b j) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left ho (by norm_num))
    _ ≤ _ := by nlinarith only [sq_nonneg ((2:ℝ)^b)]

theorem center {C : ℝ} {a b h i k : ℕ} (hC : 0 ≤ C)
    (hd : (3:ℝ)^(h+1) ≤ 2^b)
    (hf : ∀ z : Res h, z * 3^h ≠ 0 → ((i:ℝ)+1)^k * coeff h z a i (h-i) ≤ C) :
    ((i:ℝ)+1)^k * defect h (layer a b h i) ≤
      6 * C * (2:ℝ)^(a+b) := by
  let R := ((i:ℝ)+1)^k
  have hR : 0 < R := by unfold R; positivity
  have hs (z : Res h) (hz : z * 3^h ≠ 0) :
      ‖cyclicFT (sMass a h i (h-i)) z‖ ≤ C * 2^a / R := by
    rw [le_div_iff₀ hR, mul_comm _ R]
    have hb := hf z hz
    rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
    exact hb
  have he : defect h (layer a b h i) ≤
      3 * (2 * (2:ℝ)^b) * (C * 2^a / R) :=
    fourier_energy h (pMass a b h (h-i)) (sMass a h i (h-i))
      (2 * (2:ℝ)^b) (C * 2^a / R)
      (slice_energy (a := a) (j := h-i) hd) (by positivity) (by positivity) hs
  calc
    _ ≤ R * (3 * (2 * (2:ℝ)^b) * (C * 2^a / R)) :=
      mul_le_mul_of_nonneg_left he hR.le
    _ = _ := by rw [pow_add (2:ℝ) a b]; field_simp <;> ring

end CollatzDeltaOne.Positive.Windows.Central
end
