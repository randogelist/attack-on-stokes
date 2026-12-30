import CollatzDeltaOne.Positive.SharpJoint

/-! The second moment of the offsets is bounded here using only the
words of the indicated weight. On summation each word is charged once.
Adapted from the pinned Energy, Joint and Layers modules. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Averaged
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

theorem partial_energy (a b h j : ℕ) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤
      (3:ℝ)^(h+1) * 2^b + 2 * ∑ w ∈ CollatzUniformPrefixBound.slice b j, (offset w : ℝ) := by
  let S := CollatzUniformPrefixBound.slice b j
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
  have hm : (∑ x, pMass a b h j x) ≤ (2:ℝ)^b := by
    unfold pMass
    rw [massAt_total]
    exact slice_bound b j
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    le_rfl

def fee (b j : ℕ) : ℝ :=
  2 * (∑ w ∈ CollatzUniformPrefixBound.slice b j, (offset w : ℝ)) / 4^b

theorem fee_nn (b j : ℕ) : 0 ≤ fee b j := by unfold fee; positivity

theorem fee_sum (b h : ℕ) : (∑ i ∈ range (h+1), fee b (h-i)) ≤ (b:ℝ) := by
  let f := fun j : ℕ => ∑ w ∈ CollatzUniformPrefixBound.slice b j, (offset w : ℝ)
  have he : ∑ i ∈ range (h+1), f (h-i) = ∑ i ∈ range (h+1), f i := by
    refine sum_bij' (fun i _ => h-i) (fun i _ => h-i) ?_ ?_ ?_ ?_ ?_
    · intro i _; exact mem_range.mpr (by omega)
    · intro i _; exact mem_range.mpr (by omega)
    · intro i hi; have := mem_range.mp hi; omega
    · intro i hi; have := mem_range.mp hi; omega
    · intro i _; rfl
  have hs : ∑ j ∈ range (h+1), f j ≤ ∑ w : Word b, (offset w : ℝ) := by
    unfold f
    simp only [CollatzUniformPrefixBound.slice, sum_filter]
    rw [sum_comm]
    refine sum_le_sum ?_
    intro w _
    simp only [sum_ite_eq]
    split <;> first | exact le_rfl | positivity
  change (∑ i ∈ range (h+1), 2 * f (h-i) / 4^b) ≤ (b:ℝ)
  rw [← sum_div, ← mul_sum, he, div_le_iff₀ (by positivity)]
  have hn : 0 ≤ ∑ w : Word b, (offset w : ℝ) := by positivity
  linarith only [hs, hn, offset_moment b]

theorem layer_energy {a b h j : ℕ} (hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤
      ((3^64 + fee b j) * (2:ℝ)^b)^2 := by
  have hi : 2 * (∑ w ∈ CollatzUniformPrefixBound.slice b j, (offset w : ℝ)) =
      fee b j * (4:ℝ)^b := (div_mul_cancel₀ _ (by positivity : (4:ℝ)^b ≠ 0)).symm
  have hp : (4:ℝ)^b = ((2:ℝ)^b)^2 := by
    rw [← pow_mul (2:ℝ) b 2, Nat.mul_comm b 2, pow_mul (2:ℝ) 2 b]
    norm_num
  have hl : (3:ℝ)^128 + fee b j ≤ (3^64 + fee b j)^2 := by
    nlinarith only [fee_nn b j, sq_nonneg (fee b j)]
  refine (partial_energy a b h j).trans ?_
  rw [hi, hp, mul_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_right hd (by positivity)) le_rfl).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hl (sq_nonneg ((2:ℝ)^b)))

theorem central_layer {C : ℝ} {a b h i k : ℕ} (hC : 0 ≤ C)
    (hi : i ≤ h) (hd : (3:ℝ)^(h+1) ≤ 3^128 * (2:ℝ)^b)
    (hf : ∀ z : Res h, z * 3^h ≠ 0 → ((i:ℝ)+1)^k * coeff h z a i (h-i) ≤ C) :
    ((i:ℝ)+1)^k * defect h (layer a b h i) ≤
      3 * (3^64 + fee b (h-i)) * C * (2:ℝ)^(a+b) := by
  let R := ((i:ℝ)+1)^k
  have hR : 0 < R := by unfold R; positivity
  have hs (z : Res h) (hz : z * 3^h ≠ 0) :
      ‖cyclicFT (sMass a h i (h-i)) z‖ ≤ C * 2^a / R := by
    rw [le_div_iff₀ hR, mul_comm _ R]
    have hb := hf z hz
    rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
    exact hb
  have hn := fee_nn b (h-i)
  have he : defect h (layer a b h i) ≤
      3 * ((3^64 + fee b (h-i)) * (2:ℝ)^b) * (C * 2^a / R) :=
    fourier_energy h (pMass a b h (h-i)) (sMass a h i (h-i))
      ((3^64 + fee b (h-i)) * (2:ℝ)^b) (C * 2^a / R)
      (layer_energy (a := a) (j := h-i) hd) (by positivity) (by positivity) hs
  calc
    _ ≤ R * (3 * ((3^64 + fee b (h-i)) * (2:ℝ)^b) * (C * 2^a / R)) :=
      mul_le_mul_of_nonneg_left he hR.le
    _ = _ := by rw [pow_add (2:ℝ) a b]; field_simp <;> ring

theorem fee_total (a b h : ℕ) (hh : h ≤ a+b) :
    ∑ i ∈ range (h+1), ((3:ℝ)^64 + fee b (h-i)) ≤ ((a:ℝ)+b+1)*(3^64+1) := by
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range]
  have hc : ((h+1:ℕ):ℝ) ≤ (a:ℝ)+b+1 := by exact_mod_cast Nat.succ_le_succ hh
  have hb : (b:ℝ) ≤ (a:ℝ)+b+1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  rw [mul_add, mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) ((fee_sum b h).trans hb)

theorem weighted_total {a b k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hl : ∀ h ≤ a+b, ∀ i ≤ h, ((a:ℝ)+b+1)^k * defect h (layer a b h i) ≤
      ((3:ℝ)^64 + fee b (h-i))*R) :
    ((a:ℝ)+b+1)^k * err (a+b) ≤ ((a:ℝ)+b+1)^2 * ((3^64+1)*R) := by
  let U := (a:ℝ)+b+1
  have hs (h : ℕ) (hh : h ≤ a+b) :
      U^k * (∑ x : Res h, |diff h (fun y => (freq (a+b) h y : ℝ)) x|) ≤
        U * ((3^64+1)*R) := by
    have hh' : (∑ x : Res h, |diff h (fun y => (freq (a+b) h y : ℝ)) x|) ≤
        ∑ i ∈ range (h+1), defect h (layer a b h i) := by
      unfold defect
      rw [sum_comm]
      refine sum_le_sum ?_
      intro x _
      simp only [diff, freq_layers, mul_sum, ← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    refine (mul_le_mul_of_nonneg_left hh' (by unfold U; positivity : 0 ≤ U^k)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (s := range (h+1)) (fun i hi =>
      hl h hh i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
    rw [← sum_mul, ← mul_assoc U]
    exact mul_le_mul_of_nonneg_right (fee_total a b h hh) hR
  unfold err
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := range (a+b+1))
    (fun h hh => hs h (Nat.le_of_lt_succ (mem_range.mp hh)))) ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold U
  push_cast
  exact le_of_eq (by ring)
#print axioms weighted_total
end CollatzDeltaOne.Positive.Sharp.Averaged
end
