import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMPrimitive
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMLimit

/-!
# Endpoint values of the order-twelve primitive

The first Bernoulli polynomial changes by one between the two ends of
a unit interval. The remaining nonzero coefficients have indices 2j.
Consequently the boundary difference absorbs exactly one Dirichlet term.
-/

noncomputable section
namespace BKQ

private def edgeCorrection (w : ℂ) (n j : ℕ) : ℂ :=
  (emEven j : ℂ) * emRising w (2*j-1) /
    (((2*j).factorial : ℂ) * (n : ℂ) ^ (2*j-1))

private theorem edge_cpow (w : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℂ) ^ (-w) = emPower n w := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn', emPower, Complex.ofReal_log (Nat.cast_nonneg n),
    Complex.ofReal_natCast, mul_comm]

/-- Reindex the six odd values of r in 0 through 11 by j = (r+1)/2.
Keeping the summands abstract avoids expanding any analytic expression. -/
private theorem edge_reindex (a : ℂ) (g : ℕ → ℂ) :
    (∑ r ∈ Finset.range 12,
      if r = 0 then a else if r % 2 = 1 then g ((r+1)/2) else 0) =
      a + ∑ j ∈ Finset.Icc 1 6, g j := by
  have hI : Finset.Icc (1 : ℕ) 6 = Finset.Ico 1 7 := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sub _ (by norm_num : 1 ≤ 7)]
  norm_num [Finset.sum_range_succ] <;> ring

private theorem edge_sum (w : ℂ) (n : ℕ) (hn : 1 ≤ n) (e : ℂ) (he : e = 0 ∨ e = 1) :
    (∑ r ∈ Finset.range 12, (emPoly (r+1)).eval e * emRising w r *
      (n : ℂ)^(-w - (r : ℂ))) =
      (e - 1 / 2) * emPower n w +
        emPower n w * ∑ j ∈ Finset.Icc 1 6, edgeCorrection w n j := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.mul_sum, ← edge_reindex ((e - 1 / 2) * emPower n w)
    (fun j => emPower n w * edgeCorrection w n j)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [emPoly_edge r (Finset.mem_range.mp hr) e he, Complex.cpow_sub _ _ hn',
    Complex.cpow_natCast, edge_cpow w n hn]
  by_cases hz : r = 0
  · subst r
    simp [emRising]
  by_cases ho : r % 2 = 1
  · have hi : 2 * ((r + 1) / 2) = r + 1 := by omega
    simp only [if_neg hz, if_pos ho, edgeCorrection, hi, Nat.add_sub_cancel]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp [hz, ho]

/-- At the right endpoint the primitive equals the correction tail. At
the left endpoint it equals the same tail minus the term at the cutoff. -/
private theorem emPrim_at_integer (w : ℂ) (N n : ℕ) (hn : 1 ≤ n)
    (he : (n : ℂ) - (N : ℂ) = 0 ∨ (n : ℂ) - (N : ℂ) = 1) :
    emPrim w N 12 (n : ℝ) =
      emAt w n - (∑ i ∈ Finset.Ico 1 n, emPower i w) +
        ((n : ℂ) - (N : ℂ) - 1) * emPower n w := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow : (n : ℂ)^(1 - w) = (n : ℂ) * emPower n w := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hn', Complex.cpow_one, edge_cpow w n hn]
  unfold emPrim emAt
  simp only [Complex.ofReal_natCast, hpow]
  rw [edge_sum w n hn _ he]
  unfold edgeCorrection
  simp only [div_eq_mul_inv]
  ring

theorem emPrim_step (w : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    emPrim w N 12 ((N : ℝ) + 1) - emPrim w N 12 (N : ℝ) =
      emAt w (N+1) - emAt w N := by
  have hx : (N : ℝ) + 1 = ((N+1 : ℕ) : ℝ) := by rw [Nat.cast_succ]
  have he : ((N+1 : ℕ) : ℂ) - (N : ℂ) = 1 := by rw [Nat.cast_succ]; ring
  have hsum : (∑ i ∈ Finset.Ico 1 (N+1), emPower i w) =
      (∑ i ∈ Finset.Ico 1 N, emPower i w) + emPower N w := by
    rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ N+1 by omega),
      Finset.sum_Ico_eq_sub _ hN, Finset.sum_range_succ]
    ring
  rw [hx, emPrim_at_integer w N (N+1) (by omega) (Or.inr he),
    emPrim_at_integer w N N hN (Or.inl (sub_self _)), he, hsum]
  ring

end BKQ
end
