import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Comparison
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.SeriesProduct

/-!
# A finite tail bound for polynomial residuals

After the constant coordinate, the error is a finite sum of shifted
coefficient sequences. Each shift leaves a different amount of unused
base energy. The first estimate retains those individual remainders.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

private theorem tail_error_point {d : ℕ} (q : Fin d → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖errorCoeff q n‖ ^ 2 ≤
      coeffMass q * ∑ i : Fin d, ‖shiftCoeff baseCoeff i.val n‖ ^ 2 := by
  rw [errorCoeff_formula, if_neg hn, zero_sub, norm_neg]
  have ht := norm_sum_le Finset.univ
    (fun i : Fin d => (q i : ℂ) * shiftCoeff baseCoeff i.val n)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i => |q i|) (fun i => ‖shiftCoeff baseCoeff i.val n‖)
  simp only [sq_abs] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hcs

private theorem shifted_tail_sum {B : ℝ}
    (hb : ∀ M : ℕ, (∑ k ∈ Finset.range M, ‖baseCoeff k‖ ^ 2) ≤ B)
    {i H : ℕ} (hi : i ≤ H) (M : ℕ) :
    (∑ k ∈ Finset.range M, ‖shiftCoeff baseCoeff i (H + k)‖ ^ 2) ≤
      B - ∑ k ∈ Finset.range (H - i), ‖baseCoeff k‖ ^ 2 := by
  have he (k : ℕ) : shiftCoeff baseCoeff i (H + k) = baseCoeff (H - i + k) := by
    rw [shiftCoeff, if_pos (show i ≤ H + k by omega), show H + k - i = H - i + k by omega]
  have h := hb (H - i + M)
  rw [Finset.sum_range_add] at h
  simp only [he]
  rw [le_sub_iff_add_le, add_comm]
  exact h

/-- H only has to omit the constant coefficient and reach the largest shift. -/
theorem prefix_tail_le_shifted {d : ℕ} (q : Fin d → ℝ) {B : ℝ}
    (hb : ∀ M : ℕ, (∑ k ∈ Finset.range M, ‖baseCoeff k‖ ^ 2) ≤ B)
    (H M : ℕ) (hH : 0 < H) (hd : d ≤ H + 1) :
    (∑ k ∈ Finset.range M, ‖errorCoeff q k‖ ^ 2) ≤
      (∑ k ∈ Finset.range H, ‖errorCoeff q k‖ ^ 2) +
        coeffMass q * ∑ i : Fin d,
          (B - ∑ k ∈ Finset.range (H - i.val), ‖baseCoeff k‖ ^ 2) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (H + M), ‖errorCoeff q k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show M ≤ H + M by omega)) (fun _ _ _ => sq_nonneg _)
    _ = (∑ k ∈ Finset.range H, ‖errorCoeff q k‖ ^ 2) +
        ∑ k ∈ Finset.range M, ‖errorCoeff q (H + k)‖ ^ 2 :=
      Finset.sum_range_add (fun k => ‖errorCoeff q k‖ ^ 2) H M
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ k ∈ Finset.range M,
            coeffMass q * ∑ i : Fin d, ‖shiftCoeff baseCoeff i.val (H + k)‖ ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro k _
          exact tail_error_point q (show H + k ≠ 0 by omega)
        _ = coeffMass q * ∑ i : Fin d,
            ∑ k ∈ Finset.range M, ‖shiftCoeff baseCoeff i.val (H + k)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (coeffMass_nonneg q)
          intro i _
          have hi := i.isLt
          exact shifted_tail_sum hb (show i.val ≤ H by omega) M

/-- One bound on the base energy and two finite prefixes control every
prefix of the transformed error, including the empty polynomial. -/
theorem prefix_tail_le {d : ℕ} (q : Fin d → ℝ) {B : ℝ}
    (hb : ∀ M : ℕ, (∑ k ∈ Finset.range M, ‖baseCoeff k‖ ^ 2) ≤ B)
    (L M : ℕ) :
    (∑ k ∈ Finset.range M, ‖errorCoeff q k‖ ^ 2) ≤
      (∑ k ∈ Finset.range (L + d + 1), ‖errorCoeff q k‖ ^ 2) +
        (d : ℝ) * coeffMass q * (B - ∑ k ∈ Finset.range L, ‖baseCoeff k‖ ^ 2) := by
  refine (prefix_tail_le_shifted q hb (L + d + 1) M (by omega) (by omega)).trans ?_
  refine add_le_add le_rfl ?_
  calc
    _ ≤ coeffMass q * ∑ _i : Fin d, (B - ∑ k ∈ Finset.range L, ‖baseCoeff k‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (coeffMass_nonneg q)
      intro i _
      have hi := i.isLt
      have hl : L ≤ L + d + 1 - i.val := by omega
      exact sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hl) (fun _ _ _ => sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end PrimeRadialHeatIsometry.PrincipalBridge

end
