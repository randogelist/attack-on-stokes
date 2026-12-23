import RHRed.GIGAGP_E01.CX_GIGA_GP
import RHRed.AHVRSeven.Spine.A01
import RHRed.GIGAGP.Spine.FitFamily

/-!
# Same-witness conversion GPFit -> IntrinsicFit -> IsFitFamily

Expose the finite-prime height budget used privately by A01, then convert
the exact same GPFit twist to the intrinsic and ordinary fit-family
interfaces. No second existential twist is selected.

The denominator budget uses GPFit's exact gpBeta and the existing
gp_spare/gpLoose_sum chain. No Classical.choose projection-cost identity
is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace URHGIGAPreLean

open Finset Multiset Real GPArithmetic

/-- Publicly expose the finite-prime inverse-ratio height budget used
privately in AHVRSeven.A01. -/
theorem gpFit_prime_budgets_public {P} (D : Data P)
    (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) :
    (∑ l ∈ T, rowBudget D l * log l ≤ D.B₀) ∧
    (∑ l ∈ T, 9 * crudeUnit l D * log l ≤ D.x ^ 999) := by
  have L {a} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by
    grw [log_of_nat_eq_posLog, log_nat_eq_sum_factorization,
      Finsupp.sum_of_support_subset _ subset_union_right,
      ← T.subset_union_left] <;> simp_all [Nat.factorization_def]
  push_cast [rowBudget, _root_.loss, lambdaLoss, crudeUnit, add_mul,
    @mul_assoc ℝ, sum_add_distrib, ← mul_sum]
  grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)],
    sum_le_hasSum _ (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by bound)),
    L, (RHRed.AHVRSeven.A07 ..).choose_spec.2.1, classNumber_le, L, L,
    prod_le_prod' (by simp; tauto), prod_const, Nat.card_Ioc,
    tsub_tsub_le_tsub_add, add_tsub_cancel_left]
  push_cast [↓log_of_nat_eq_posLog, sub_half, Nat.cast_natAbs,
    abs_discr_eq_rootDiscr_pow, finrank_eq_two_mul_card_infinitePlace]
  all_goals try exact neg_one_lt_zero.le.trans (Nat.cast_nonneg _)
  exacts [⟨add_halves D.B₀ ▸ add_le_add D.le_of_hasLogBound D.le_of_hasLogBound,
    D.le_of_hasLogBound⟩, D.nat_le_of_hasLogBound, D.algebraMap_mem_cycloField]

/-- GPFit already contains the local denominator tests. Its exact gpBeta
budget has finite total at most B0 by gp_spare and gpLoose_sum. -/
theorem gpFit_to_intrinsicFit {P} (D : Data P)
    {θ : PrimePadicIso → D.MFoldTwist} (o : D.GPFit θ) :
    RHRed.AHVRSeven.IntrinsicFit D θ := by
  refine ⟨o.coprime, ?_, ?_⟩
  · intro j
    refine RHRed.AHVRSeven.budget_of_tests D θ j
      (fun p ↦ gpBeta D p)
      (fun T hT ↦ ?_)
      (fun i ↦ o.proj j i)
    calc
      (∑ l ∈ T, gpBeta D l) ≤ ∑ l ∈ T, gpLoose D l := by
        apply sum_le_sum
        intro l hl
        have h := gp_spare D l
        have hn : 0 ≤ gpExtra D * D.gpUnit l := by positivity
        unfold Data.gpBeta gpLoose at *
        linarith
      _ ≤ D.B₀ := gpLoose_sum D T hT
  · intro j p s hp
    apply HeightLe.of_le
    · intro T hT
      exact (gpFit_prime_budgets_public D T hT).2
    · intro i
      exact o.inv i j p s hp

/-- The same GPFit witness yields IsFitFamily; the twist is unchanged. -/
theorem gpFit_to_isFitFamily {P} (D : Data P)
    {θ : PrimePadicIso → D.MFoldTwist} (o : D.GPFit θ) :
    D.IsFitFamily θ :=
  (RHRed.AHVRSeven.fit_iff_intrinsic D θ).2 (gpFit_to_intrinsicFit D o)

/-- One witness carries both interfaces, obtained from the existing
GPFit existence theorem without combining independent existential choices. -/
theorem exists_gpFit_and_isFitFamily {P} (D : Data P) :
    ∃ θ, D.GPFit θ ∧ D.IsFitFamily θ := by
  obtain ⟨θ, o⟩ := D.exists_gpFit
  exact ⟨θ, o, gpFit_to_isFitFamily D o⟩

end URHGIGAPreLean
