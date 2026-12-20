import Mathlib

/-! The Dedekind zeta function as a sum over integral ideals. The zero
ideal contributes zero, consistent with the convention for LSeries.term. -/

noncomputable section
namespace FrontierPrime.EP
open Filter NumberField
open scoped Topology
set_option autoImplicit false

variable (K : Type) [Field K] [NumberField K]

def weight (z : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  LSeries.term (fun _ => 1) z (Ideal.absNorm I)

theorem weight_zero (z : ℂ) : weight K z 0 = 0 := by
  simp [weight]

theorem weight_one (z : ℂ) : weight K z 1 = 1 := by
  simp [weight, LSeries.term_def]

theorem weight_mul (z : ℂ) (I J : Ideal (𝓞 K)) :
    weight K z (I * J) = weight K z I * weight K z J := by
  simp only [weight, map_mul]
  by_cases hI : Ideal.absNorm I = 0
  · simp [hI]
  by_cases hJ : Ideal.absNorm J = 0
  · simp [hJ]
  rw [LSeries.term_of_ne_zero (mul_ne_zero hI hJ), LSeries.term_of_ne_zero hI,
    LSeries.term_of_ne_zero hJ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    div_mul_div_comm, one_mul]

private abbrev normFiber (n : ℕ) := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private def coeff (n : ℕ) : ℂ := Nat.card (normFiber K n)

/-- Use the same norm counting limit as the class number formula, retaining
the absolute convergence conclusion on the entire open half-plane. -/
private theorem coeff_summable {z : ℂ} (hz : 1 < z.re) :
    Summable (LSeries.term (coeff K) z) := by
  have hlim : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hs : LSeriesSummable (fun k => ((Nat.card (normFiber K k) : ℝ) : ℂ)) z := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun k => (Nat.card (normFiber K k) : ℝ)) ?_
      (fun _ => Nat.cast_nonneg _) zero_le_one hz
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := NumberField.dedekindZeta_residue K) (by simpa [normFiber] using hlim)
  change Summable (LSeries.term (fun n => (Nat.card (normFiber K n) : ℂ)) z)
  simpa only [LSeriesSummable, Complex.ofReal_natCast] using hs

/-- All the weights on a norm fibre coincide, so summing their norms
also gives the norm of the resulting term. -/
private theorem fiber_sums (z : ℂ) (n : ℕ) :
    HasSum (fun I : normFiber K n => weight K z I.val) (LSeries.term (coeff K) z n) ∧
    HasSum (fun I : normFiber K n => ‖weight K z I.val‖) ‖LSeries.term (coeff K) z n‖ := by
  classical
  letI : Fintype (normFiber K n) :=
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype
  have hw (I : normFiber K n) : weight K z I.val = LSeries.term (fun _ => 1) z n := by
    rw [weight, I.property]
  have ht : LSeries.term (coeff K) z n =
      (Nat.card (normFiber K n) : ℂ) * LSeries.term (fun _ => 1) z n := by
    by_cases hn : n = 0
    · simp [hn]
    simp only [LSeries.term_of_ne_zero hn, coeff, ← mul_div_assoc, mul_one]
  rw [ht]
  constructor
  · simpa only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card] using
      (hasSum_fintype (fun I : normFiber K n => weight K z I.val))
  · rw [norm_mul, Complex.norm_natCast]
    simpa only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card] using
      (hasSum_fintype (fun I : normFiber K n => ‖weight K z I.val‖))

theorem hasSum_weight {z : ℂ} (hz : 1 < z.re) :
    HasSum (weight K z) (NumberField.dedekindZeta K z) := by
  let F : (Σ n : ℕ, normFiber K n) → ℂ := fun p => weight K z p.2.val
  have hs := coeff_summable K hz
  have hnorm : Summable (fun p => ‖F p‖) := by
    refine (summable_sigma_of_nonneg (f := fun p => ‖F p‖) (fun _ => norm_nonneg _)).mpr
      ⟨fun n => (fiber_sums K z n).2.summable, ?_⟩
    exact (summable_norm_iff.mpr hs).congr fun n => (fiber_sums K z n).2.tsum_eq.symm
  have hF : HasSum F (∑' n, LSeries.term (coeff K) z n) :=
    HasSum.sigma_of_hasSum hs.hasSum (fun n => (fiber_sums K z n).1) hnorm.of_norm
  exact ((Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => Ideal.absNorm I)).hasSum_iff
    (f := weight K z)).mp hF

end FrontierPrime.EP
end
