import CanonicalURH.M149Transfer.Spine.Roots

/-! Reciprocal identity for (82) and (84) in variational form. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
variable {L : ℕ}

def evalMass (L : ℕ) (z : ℂ) : ℝ :=
  ∑ i : Fin (L+1), ‖z ^ (i : ℕ)‖^2

theorem eval_le_mass (q : Coeff L) (z : ℂ) :
    ‖peval q z‖^2 ≤ mass q * evalMass L z := by
  have ht : ‖peval q z‖ ≤ ∑ i, ‖q i‖ * ‖z ^ (i : ℕ)‖ := by
    unfold peval
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, le_refl]
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖q i‖) (fun i => ‖z ^ (i : ℕ)‖))

theorem evalMass_pos (L : ℕ) (z : ℂ) : 0 < evalMass L z := by
  have ht := eval_le_mass (unitPoly L) z
  simp only [eval_unitPoly,mass_unitPoly,norm_one,one_pow,one_mul] at ht
  exact lt_of_lt_of_le zero_lt_one ht

namespace Blocks
variable (B : Blocks L)

theorem price_pos (J : ℕ) (z : ℂ) : 0 < B.price J z := by
  have hm := evalMass_pos L z
  apply (one_div_pos.mpr hm).trans_le
  unfold price
  apply le_csInf
  · exact ⟨B.cost J (unitPoly L),unitPoly L,eval_unitPoly L z,rfl⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hh := eval_le_mass q z
    rw [hq,norm_one,one_pow] at hh
    exact ((div_le_iff₀ hm).mpr hh).trans (B.mass_le_cost J q)

def quotients (J : ℕ) (z : ℂ) : Set ℝ :=
  {x | ∃ q : Coeff L, 0 < mass q ∧ x = ‖peval q z‖^2 / B.cost J q}

def kernel84 (J : ℕ) (z : ℂ) : ℝ := sSup (B.quotients J z)

theorem quotient_le (J : ℕ) (z : ℂ) {x : ℝ} (hx : x ∈ B.quotients J z) :
    x ≤ 1 / B.price J z := by
  obtain ⟨q,hq,rfl⟩ := hx
  have hc := hq.trans_le (B.mass_le_cost J q)
  rw [div_le_div_iff₀ hc (B.price_pos J z),one_mul]
  exact B.evaluation_cost J q z

theorem quotient_le_kernel (J : ℕ) (z : ℂ) (q : Coeff L) (hq : 0 < mass q) :
    ‖peval q z‖^2 / B.cost J q ≤ B.kernel84 J z := by
  unfold kernel84
  refine le_csSup ?_ (show ‖peval q z‖^2 / B.cost J q ∈ B.quotients J z from ⟨q,hq,rfl⟩)
  exact ⟨1 / B.price J z,fun _ => B.quotient_le J z⟩

theorem kernel_pos (J : ℕ) (z : ℂ) : 0 < B.kernel84 J z := by
  have hq : 0 < mass (unitPoly L) := by simp
  have hc := hq.trans_le (B.mass_le_cost J (unitPoly L))
  have hk := B.quotient_le_kernel J z (unitPoly L) hq
  rw [eval_unitPoly,norm_one,one_pow] at hk
  exact (one_div_pos.mpr hc).trans_le hk

theorem price_eq_one_div_kernel (J : ℕ) (z : ℂ) :
    B.price J z = 1 / B.kernel84 J z := by
  have hp := B.price_pos J z
  have hk := B.kernel_pos J z
  apply le_antisymm
  · have hu : B.kernel84 J z ≤ 1 / B.price J z := by
      unfold kernel84
      apply csSup_le
      · exact ⟨‖peval (unitPoly L) z‖^2 / B.cost J (unitPoly L),unitPoly L,by simp,rfl⟩
      · exact fun _ => B.quotient_le J z
    rw [le_div_iff₀ hk, mul_comm]
    exact (le_div_iff₀ hp).mp hu
  · unfold price
    apply le_csInf
    · exact ⟨B.cost J (unitPoly L),unitPoly L,eval_unitPoly L z,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      have hc := hp.trans_le (B.price_le J z q hq)
      have hm : 0 < mass q := by
        have hh := eval_le_mass q z
        rw [hq,norm_one,one_pow] at hh
        exact (one_div_pos.mpr (evalMass_pos L z)).trans_le
          ((div_le_iff₀ (evalMass_pos L z)).mpr hh)
      have hl := B.quotient_le_kernel J z q hm
      rw [hq,norm_one,one_pow] at hl
      rw [div_le_iff₀ hk, mul_comm]
      exact (div_le_iff₀ hc).mp hl

theorem grid_value (J : ℕ) (z : ℂ) :
    margin z^(2*L) * B.price J z = margin z^(2*L) / B.kernel84 J z := by
  rw [B.price_eq_one_div_kernel, ← mul_div_assoc, mul_one]

end Blocks
end UniversalRHTransfer
end
