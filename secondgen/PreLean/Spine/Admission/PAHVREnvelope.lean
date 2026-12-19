import PreLean.Spine.Admission.PAHVRRelation
import PreLean.Spine.Admission.PAHVRApprox
import PreLean.Spine.Admission.PAHVRCap
import PreLean.Spine.Admission.PAHVRFiniteInput
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith

/-!
# One scalar sequence testing the entire family

Enumerate the nonzero rational polynomials, with repetitions allowed.
At step n take the first n evaluations. Capping the reciprocal for entry
j at 2^(n/(j+1)) prevents later entries from producing a spurious fixed
positive growth rate. The quotient in the exponent is natural division.
-/
noncomputable section

namespace Secondgen.Admission
open Filter
open scoped Topology

/-- A fixed zero evaluation eventually reaches its cap, which grows at
a positive exponential rate even with the floor in the exponent. -/
theorem ahvrEnvelope_obstruction {u : ℕ → ℕ → ℝ} (j : ℕ)
    (h : Tendsto (fun n => (2 : ℝ) ^ n * u j n) atTop (𝓝 0)) :
    ¬ HasSubexponentialGrowth (ahvrEnvelope u) := by
  intro hg
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let ε := Real.log 2 / (2 * ((j + 1 : ℕ) : ℝ))
  have hε : 0 < ε := div_pos hlog (by positivity)
  obtain ⟨n, ⟨hn, hu⟩, hbound⟩ := (((eventually_ge_atTop (2 * (j + 1))).and
    (h.eventually (gt_mem_nhds zero_lt_one))).and (hg ε hε)).exists
  have hsmall : u j n ≤ (ahvrCap j n)⁻¹ := by
    have hh : u j n ≤ ((2 : ℝ) ^ n)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
      exact le_of_lt hu
    exact hh.trans (inv_anti₀ (ahvrCap_pos j n)
      (pow_le_pow_right₀ one_le_two (Nat.div_le_self _ _)))
  have he : ahvrCappedEntry u j n = ahvrCap j n := by
    rw [ahvrCappedEntry, max_eq_left hsmall, inv_inv]
  have hc : ahvrCap j n ≤ Real.exp (ε * (n : ℝ)) := by
    rw [← he]
    exact (ahvrEnvelope_ge (by omega : j < n)).trans hbound
  have hd : n < 2 * ((j + 1) * (n / (j + 1))) := by
    have hm := Nat.mod_add_div n (j + 1)
    have hl : n % (j + 1) < j + 1 := Nat.mod_lt n (Nat.succ_pos j)
    omega
  have hr : (n : ℝ) < 2 * (((j + 1 : ℕ) : ℝ) * ((n / (j + 1) : ℕ) : ℝ)) := by
    exact_mod_cast hd
  have hlt : ε * (n : ℝ) < Real.log (ahvrCap j n) := by
    unfold ε ahvrCap
    rw [Real.log_pow, div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    exact (mul_lt_mul_of_pos_left hr hlog).trans_eq (by ring)
  exact (not_lt.mpr ((Real.log_le_iff_le_exp (ahvrCap_pos j n)).mpr hc)) hlt

abbrev AHVRPolynomial := {p : Poly // p ≠ 0}

theorem exists_ahvr_enumeration : ∃ P : ℕ → AHVRPolynomial, Function.Surjective P := by
  have : Countable Poly := (show Function.Injective
      (fun p : Poly => AddMonoidAlgebra.coeff p) from AddMonoidAlgebra.coeff_injective).countable
  have : Nonempty AHVRPolynomial := ⟨⟨1, one_ne_zero⟩⟩
  exact exists_surjective_nat AHVRPolynomial

/-- Any surjective enumeration works. This choice makes no complexity claim. -/
def ahvrEnumeration : ℕ → AHVRPolynomial := Classical.choose exists_ahvr_enumeration

def ahvrEvaluationSizes (P : ℕ → AHVRPolynomial) (X : ℕ → Index → ℂ) (j n : ℕ) : ℝ :=
  ‖MvPolynomial.aeval (X n) (P j).val‖

/-- This formulation tests all nonzero polynomials, without presupposing a
way to recognize which polynomials are relations. -/
theorem algebraicIndependent_iff_ahvr_envelope (P : ℕ → AHVRPolynomial)
    (hP : Function.Surjective P) (X : ℕ → Index → ℂ)
    (hX : ∀ i, Tendsto (fun n : ℕ => (2 : ℝ) ^ n * ‖X n i - zetaJet i‖) atTop (𝓝 0)) :
    AlgebraicIndependent ℚ zetaJet ↔
      HasSubexponentialGrowth (ahvrEnvelope (ahvrEvaluationSizes P X)) := by
  constructor
  · intro h
    apply ahvrEnvelope_subexponential (v := fun j => ‖evalP (P j).val‖)
    · intro j
      have ht : Tendsto (fun n => MvPolynomial.aeval (X n) (P j).val) atTop
          (𝓝 (evalP (P j).val)) := by
        apply tendsto_iff_norm_sub_tendsto_zero.mpr
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (ahvr_approx_eval hX (P j).val)
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
      exact ht.norm
    · intro j
      apply norm_pos_iff.mpr
      intro he
      exact (P j).property (relation_zero_of_independent h ((relation_iff_eval_eq_zero _).mpr he))
  · intro hg
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hne
    obtain ⟨j, hj⟩ := hP ⟨p, hne⟩
    refine ahvrEnvelope_obstruction j ?_ hg
    have hz : evalP p = 0 := hp
    simpa only [ahvrEvaluationSizes, hj, hz, sub_zero] using ahvr_approx_eval hX p

/-- A single sequence of capped reciprocal evaluations at finite Dirichlet sums.
The term counts and the chosen enumeration are noncomputable. -/
def ahvrScalarGrowth : ℕ → ℝ :=
  ahvrEnvelope (ahvrEvaluationSizes ahvrEnumeration ahvrFiniteInput)

theorem ahvrScalarGrowth_ge_one (n : ℕ) : 1 ≤ ahvrScalarGrowth n :=
  ahvrEnvelope_ge_one _ n

theorem algebraicIndependent_iff_ahvr_scalar_growth :
    AlgebraicIndependent ℚ zetaJet ↔ HasSubexponentialGrowth ahvrScalarGrowth :=
  algebraicIndependent_iff_ahvr_envelope ahvrEnumeration (Classical.choose_spec
    exists_ahvr_enumeration) ahvrFiniteInput ahvrFiniteInput_accuracy

end Secondgen.Admission
