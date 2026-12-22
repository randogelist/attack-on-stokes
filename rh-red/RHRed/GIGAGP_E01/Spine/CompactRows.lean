import RHRed.GIGAGP_E01.Spine.Shared

/-!
Use fitted twists to prove a real inequality for the actual short rows.
The certificate is then instantiated with a single rational scalar.
The separate Rows module retains the original determinant comparison.
-/

set_option autoImplicit false

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section
variable {Q : Parameters} (D : Data Q)

/-- For the short rows, a single integer encodes all local exponents.
The cost used for the volume inequality is half its logarithm. -/
theorem gp_index_den {l nt : ℕ} {y : Fin l → D.rows} {δ : ℝ} (I : D.GPIndexLe y nt δ) :
    ∃ B : ℕ, B ≠ 0 ∧ (∀ p, B.factorization p = 2 * D.gpIndexPower nt p) ∧
      D.IndexLe y (log (B : ℝ) / 2) := by
  obtain ⟨η, _, hη, he⟩ := gp_rounded_table D 0 nt
  have hv (p : ℕ) : η p = 2 * D.gpIndexPower nt p := by simp [he p]
  refine ⟨C η, C_ne_zero hη, fun p => by rw [factorization_C hη, hv],
    D.gpIndex nt, fun U => ?_, I.2⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, Finset.mul_sum,
    log_nat_eq_sum_factorization, factorization_C hη, Finsupp.sum_of_support_subset η
      (show η.support ⊆ U ∪ η.support from subset_union_right)
      (fun p t : ℕ => (t : ℝ) * log p) (by simp)]
  simp only [hv, Data.gpIndex, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))

/-- The factor 2 is the one in primeSum_eq_sum_localAsk. -/
lemma gp_forced_arch (σ : ℂ ≃+* ℂ) :
    exp ((D.rowDim : ℝ) * D.m * D.k * (D.gpJet - D.dirCost)) ≤ ‖σ (gpPplus D)‖ := by
  have he : D.gpJet - D.dirCost = ∑ p ∈ gpPrimes D, 2 * D.forcedPart p * log p := by
    unfold Data.gpJet Data.dirCost
    rw [sum_sub_distrib, sub_sub_cancel]
    have hσ (τ : D.Φ) := D.primeSum_eq_sum_localAsk (U := ⌈D.x₁⌉₊) le_rfl τ
      (D.le_of_hasLogBound : D.nominalWeight τ ≤ D.a)
    simp_rw [hσ]
    rw [sum_comm]
    simp only [gpPrimes, Data.forcedPart, mul_sum, sum_mul]
  rw [he, mul_sum, exp_sum, gpPplus, map_prod, norm_prod]
  refine prod_le_prod (fun _ _ => (exp_pos _).le) fun p hp => ?_
  have hpos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← exp_log (pow_pos hpos (gpExponent D p)),
    Real.log_pow, exp_le_exp]
  have hc : 2 * (D.rowDim : ℝ) * D.m * D.k * D.forcedPart p ≤ (gpExponent D p : ℝ) :=
    Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (log_natCast_nonneg p))
  exact le_of_eq (by ac_rfl)

/-- Since r + 1 = k + m, the surplus over five budgets is 2m(m−1)B₀. -/
lemma gp_reserve {l : ℕ} (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l) :
    l * (D.x ^ 99 + 5 * D.budget) +
      D.rowDim * (D.logB * D.budget + (D.m : ℝ)^2 * D.t * D.x^999) ≤
    l * (D.logB * D.budget) +
      D.rowDim * (D.m * (2 * (D.r : ℝ) + 3 * D.k) * D.B₀) := by
  have hmk : D.budget = (D.m : ℝ) * D.k * D.B₀ := by
    unfold Data.B₀
    have hp : 0 < (D.m : ℝ) * D.k := Data.HasLogBound.pos D
    simpa only [Nat.cast_mul] using (mul_div_cancel₀ D.budget hp.ne').symm
  have hr : (D.r : ℝ) = D.k + (D.m : ℝ) - 1 :=
    eq_sub_of_add_eq (by exact_mod_cast D.r_add)
  have hs : D.x^99 + (D.m : ℝ)^2 * D.t * D.x^999 +
      4 / D.b^2 * (D.logB * D.budget - (D.x^99 + 5 * D.budget)) + 2 * (D.m : ℝ) * D.B₀ ≤
      2 * (D.m : ℝ)^2 * D.B₀ := D.le_of_hasLogBound
  have hl := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr D.gp_short_cost_le)
  rw [hmk] at hl hs ⊢
  rw [hr]
  apply sub_nonneg.mp
  convert add_nonneg (sub_nonneg.mpr hl)
    (mul_nonneg (Nat.cast_nonneg D.rowDim) (sub_nonneg.mpr hs)) using 1 <;> ring

end
end GPArithmetic
