import CanonicalURH.M149Transfer.Spine.Window

/-! The forward estimate of BX44, using one polynomial for every prefix. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
variable {L : ℕ}

def Root67 (w : ℂ) : Prop :=
  (w.re = -(1/2) ∨ w.re = 0 ∨ w.re = 1/2) ∧ |w.im| ≤ 16

def Monic67 (q : Coeff L) : Prop :=
  ∃ ξ : Fin L → ℂ, (∀ i, Root67 (ξ i)) ∧ ∀ z, peval q z = ∏ i, (z - ξ i)

theorem root_distance (z w : ℂ) (hw : Root67 w) : margin z ≤ ‖z-w‖ := by
  unfold margin
  apply le_trans _ (Complex.abs_re_le_norm (z-w))
  rw [Complex.sub_re]
  rcases hw.1 with h | h | h
  · apply (min_le_right _ _).trans
    rw [h]
    linarith [neg_le_abs z.re, le_abs_self (z.re - -(1/2))]
  · rw [h,sub_zero]
    exact min_le_left _ _
  · apply (min_le_right _ _).trans
    rw [h]
    linarith [le_abs_self z.re, neg_le_abs (z.re - 1/2)]

theorem eval_lower {q : Coeff L} (h : Monic67 q) {J : ℕ} {z : ℂ}
    (hz : Grid J z) : margin z ^ L ≤ ‖peval q z‖ := by
  obtain ⟨ξ,hr,he⟩ := h
  rw [he, norm_prod]
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  calc
    _ = ∏ _i : Fin L, margin z := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hm) (fun i _ => root_distance z (ξ i) (hr i))

def scale (a : ℂ) (q : Coeff L) : Coeff L := fun i => a * q i

theorem peval_scale (a : ℂ) (q : Coeff L) (z : ℂ) :
    peval (scale a q) z = a * peval q z := by
  simp only [peval, scale, Finset.mul_sum, mul_assoc]

theorem mass_scale (a : ℂ) (q : Coeff L) :
    mass (scale a q) = ‖a‖^2 * mass q := by
  simp only [mass, scale, norm_mul, mul_pow, Finset.mul_sum]

namespace Blocks
variable (B : Blocks L)

theorem slice_scale (j : ℕ) (a : ℂ) (q : Coeff L) :
    B.slice j (scale a q) = ‖a‖^2 * B.slice j q := by
  unfold slice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he : (∑ i, scale a q i * B.leg j t r i) = a * ∑ i, q i * B.leg j t r i := by
    simp only [scale, Finset.mul_sum, mul_assoc]
  rw [he, norm_mul, mul_pow, mul_div_assoc]

theorem cost_scale (J : ℕ) (a : ℂ) (q : Coeff L) :
    B.cost J (scale a q) = ‖a‖^2 * B.cost J q := by
  unfold cost
  rw [mass_scale, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [B.slice_scale, mul_div_assoc]

/-- Homogeneous evaluation bound including the case Q(z) = 0. -/
theorem evaluation_cost (J : ℕ) (q : Coeff L) (z : ℂ) :
    ‖peval q z‖^2 * B.price J z ≤ B.cost J q := by
  by_cases h : peval q z = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact (mass_nonneg q).trans (B.mass_le_cost J q)
  have he : peval (scale (peval q z)⁻¹ q) z = 1 := by
    rw [peval_scale, inv_mul_cancel₀ h]
  have hn : ‖peval q z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have hp := B.price_le J z _ he
  rw [B.cost_scale, norm_inv, inv_pow] at hp
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul])

theorem score_of_monic (J : ℕ) {q : Coeff L} (h : Monic67 q) :
    B.score J ≤ B.cost J q := by
  apply B.score_le
  intro z hz
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  rw [Nat.mul_comm 2 L, pow_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hm L) (eval_lower h hz) 2)
    (B.price_nonneg J z)).trans (B.evaluation_cost J q z)

end Blocks

def RootEnergy (W : Window) : Prop :=
  ∃ L, Allowed L ∧ ∃ q : Coeff L, Monic67 q ∧ ∃ C : ℝ,
    ∀ J : ℕ, 1 ≤ J → (W L).cost J q ≤ C

theorem fixed_of_rootEnergy {W : Window} (h : RootEnergy W) : W.Fixed := by
  obtain ⟨L,hL,q,hq,C,hC⟩ := h
  exact ⟨L,hL,C,fun J hJ => ((W L).score_of_monic J hq).trans (hC J hJ)⟩

end UniversalRHTransfer
end
