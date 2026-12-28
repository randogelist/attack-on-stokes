import Mathlib

/-!
BX41 and BX44. After rounding, express the 80 height cells in
the Legendre basis. The integrated square of mode r on a cell of
length 1/4 is 1/(4(2r+1)). No continuation is a field of this type.
-/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

abbrev Coeff (L : ℕ) := Fin (L + 1) → ℂ

/-- Slot j uses m = 2^(j+1). The legs have already been subtracted. -/
structure Blocks (L : ℕ) where
  leg : (j : ℕ) → Fin 80 → Fin (32 * 2^(j+1) + 1) → Coeff L

variable {L : ℕ}

def mass (q : Coeff L) : ℝ := ∑ i, ‖q i‖ ^ 2
def peval (q : Coeff L) (z : ℂ) : ℂ := ∑ i, q i * z ^ (i : ℕ)
def unitPoly (L : ℕ) : Coeff L := fun i => if i = 0 then 1 else 0

@[simp] theorem eval_unitPoly (L : ℕ) (z : ℂ) : peval (unitPoly L) z = 1 := by
  rw [peval, Finset.sum_eq_single (0 : Fin (L+1))]
  · simp [unitPoly]
  · intro i _ hi
    simp [unitPoly,hi]
  · simp

@[simp] theorem mass_unitPoly (L : ℕ) : mass (unitPoly L) = 1 := by
  rw [mass, Finset.sum_eq_single (0 : Fin (L+1))]
  · simp [unitPoly]
  · intro i _ hi
    simp [unitPoly,hi]
  · simp

theorem quarter_real : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num

theorem mass_nonneg (q : Coeff L) : 0 ≤ mass q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_at_quarter (q : Coeff L) (h : peval q (1/4) = 1) :
    1 ≤ ((L : ℝ) + 1) * mass q := by
  have hn : ‖(1/4 : ℂ)‖ ≤ 1 := by
    rw [quarter_real, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsum : (1 : ℝ) ≤ ∑ i, ‖q i‖ := by
    calc
      (1 : ℝ) = ‖peval q (1/4)‖ := by rw [h, norm_one]
      _ ≤ ∑ i, ‖q i * (1/4 : ℂ) ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖q i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)
  have hc : (∑ i, ‖q i‖)^2 ≤ ((L : ℝ) + 1) * mass q := by
    simpa [mass] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (L+1))) (fun _ => (1 : ℝ)) (fun i => ‖q i‖)
  exact le_trans (by nlinarith only [hsum] : (1 : ℝ) ≤ (∑ i, ‖q i‖)^2) hc

namespace Blocks

def slice (B : Blocks L) (j : ℕ) (q : Coeff L) : ℝ :=
  ∑ t : Fin 80, ∑ r : Fin (32 * 2^(j+1) + 1),
    ‖∑ i, q i * B.leg j t r i‖^2 / (4 * (2 * ((r : ℕ) : ℝ) + 1))

def cost (B : Blocks L) (J : ℕ) (q : Coeff L) : ℝ :=
  mass q + ∑ j ∈ Finset.range J, B.slice j q / ((j : ℝ) + 1)

/-- The Rayleigh infimum of I plus the weighted Gram sum. -/
def mu (B : Blocks L) (J : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ q : Coeff L, 0 < mass q ∧ r = B.cost J q / mass q}

/-- Normalized evaluation version of the inverse kernel in (84). -/
def price (B : Blocks L) (J : ℕ) (z : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ q : Coeff L, peval q z = 1 ∧ r = B.cost J q}

variable (B : Blocks L)

theorem slice_nonneg (j : ℕ) (q : Coeff L) : 0 ≤ B.slice j q := by
  unfold slice
  apply Finset.sum_nonneg
  intro t _
  apply Finset.sum_nonneg
  intro r _
  positivity

theorem mass_le_cost (J : ℕ) (q : Coeff L) : mass q ≤ B.cost J q := by
  unfold cost
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    div_nonneg (B.slice_nonneg j q) (by positivity))

theorem cost_mono {J K : ℕ} (h : J ≤ K) (q : Coeff L) : B.cost J q ≤ B.cost K q := by
  unfold cost
  apply add_le_add le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun j _ _ => div_nonneg (B.slice_nonneg j q) (by positivity))

theorem one_le_mu (J : ℕ) : 1 ≤ B.mu J := by
  unfold mu
  apply le_csInf
  · exact ⟨B.cost J (unitPoly L) / mass (unitPoly L), unitPoly L, by simp, rfl⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (one_le_div hq).mpr (B.mass_le_cost J q)

theorem mu_le (J : ℕ) (q : Coeff L) (hq : 0 < mass q) :
    B.mu J ≤ B.cost J q / mass q := by
  unfold mu
  refine csInf_le ?_ ⟨q,hq,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact (one_le_div hp).mpr (B.mass_le_cost J p)

theorem price_nonneg (J : ℕ) (z : ℂ) : 0 ≤ B.price J z := by
  unfold price
  apply le_csInf
  · exact ⟨B.cost J (unitPoly L), unitPoly L, eval_unitPoly L z, rfl⟩
  · rintro _ ⟨q,_,rfl⟩
    exact (mass_nonneg q).trans (B.mass_le_cost J q)

theorem price_le (J : ℕ) (z : ℂ) (q : Coeff L) (h : peval q z = 1) :
    B.price J z ≤ B.cost J q := by
  unfold price
  refine csInf_le ?_ ⟨q,h,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨p,_,rfl⟩
  exact (mass_nonneg p).trans (B.mass_le_cost J p)

theorem price_mono {J K : ℕ} (h : J ≤ K) (z : ℂ) : B.price J z ≤ B.price K z := by
  unfold price
  apply le_csInf
  · exact ⟨B.cost K (unitPoly L), unitPoly L, eval_unitPoly L z, rfl⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (B.price_le J z q hq).trans (B.cost_mono h q)

theorem mu_le_price (J : ℕ) : B.mu J ≤ ((L : ℝ)+1) * B.price J (1/4) := by
  have hn : 0 < (L : ℝ) + 1 := by positivity
  rw [mul_comm, ← div_le_iff₀ hn]
  unfold price
  apply le_csInf
  · exact ⟨B.cost J (unitPoly L), unitPoly L, eval_unitPoly L (1/4), rfl⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hm := mass_at_quarter q hq
    have hp : 0 < mass q := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos hn.le h
      linarith
    have hc : 0 ≤ B.cost J q := (mass_nonneg q).trans (B.mass_le_cost J q)
    rw [div_le_iff₀ hn]
    apply (B.mu_le J q hp).trans
    rw [div_le_iff₀ hp, mul_assoc]
    exact le_mul_of_one_le_right hc hm

end Blocks
end UniversalRHTransfer
end
