import M149.ComputationalTransfer.Spine.Transfer
import Conclusion

/-!
M149 computational transfer. The M149 theorem is used only as an equivalence.
The comparison and growth theorems below never call M149.nonhalting.
-/
set_option autoImplicit false

open Filter
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

namespace M149.ComputationalTransfer

/-- The project certificate is exposed as an ordinary premise in this version. -/
theorem ratios_iff_grh_of_finite (finite : M149.Bounded.checkAll = true) (P : ℕ → Bool) :
    AllRatios P ↔ DirichletLZerosOnLine ∧ ∀ k, P k = true :=
  (ratios_iff_blank P).trans (and_congr (M149.iff_of_finite finite) Iff.rfl)

/-- The native version uses the existing bounded certificate through blank_iff_grh. -/
theorem ratios_iff_grh (P : ℕ → Bool) :
    AllRatios P ↔ DirichletLZerosOnLine ∧ ∀ k, P k = true :=
  (ratios_iff_blank P).trans (and_congr M149.blank_iff_grh Iff.rfl)

theorem tests_iff_grh (P : ℕ → Bool) :
    (∀ q n : ℕ, Admissible q n → test P q n = true) ↔
      DirichletLZerosOnLine ∧ ∀ k, P k = true :=
  (checks_iff_test P).symm.trans ((ratios_iff_checks P).symm.trans (ratios_iff_grh P))

/-- The analytic conclusion is unconditional. The conjunction records the
extra content of requiring every admissible comparison, even the small ones. -/
theorem main (P : ℕ → Bool) (hP : Computable P) :
    Computable (cap P) ∧
    Computable₂ (test P) ∧
    Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 (verdict P)) ∧
    (Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 0) ↔ ∀ k, P k = true) ∧
    (Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 1) ↔ ∃ k, P k = false) ∧
    ((∀ q n : ℕ, Admissible q n → ratio P q n ≤ 1) ↔
      DirichletLZerosOnLine ∧ ∀ k, P k = true) :=
  ⟨computable_cap hP, computable_test hP, limit_even P, limit_zero_iff P,
   limit_one_iff P, ratios_iff_grh P⟩

/-- The universal closure of any Mathlib computable predicate. -/
theorem predicate (P : ℕ → Prop) (hP : ComputablePred P) :
    ∃ b : ℕ → Bool, Computable b ∧ (∀ k, b k = true ↔ P k) ∧
      Computable₂ (test b) ∧
      (Tendsto (fun n : ℕ => signal b (2*n)) atTop (𝓝 0) ↔ ∀ k, P k) ∧
      (AllRatios b ↔ DirichletLZerosOnLine ∧ ∀ k, P k) := by
  obtain ⟨d, hd⟩ := hP
  letI : DecidablePred P := d
  let b : ℕ → Bool := fun k => decide (P k)
  have hb : Computable b := hd
  have he (k : ℕ) : b k = true ↔ P k := by simp [b]
  have hall : (∀ k, b k = true) ↔ ∀ k, P k := forall_congr' he
  exact ⟨b, hb, he, computable_test hb, (limit_zero_iff b).trans hall,
    (ratios_iff_grh b).trans (and_congr Iff.rfl hall)⟩

/-- Mathlib partial recursive programs. The variable code is an input to
the new arithmetic test, separate from the fixed M149 blank configuration. -/
theorem program (c : Code) (x : ℕ) :
    Computable₂ (test (survives c x)) ∧
    (Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 0) ↔ ¬ (eval c x).Dom) ∧
    (Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 1) ↔ (eval c x).Dom) ∧
    (AllRatios (survives c x) ↔ DirichletLZerosOnLine ∧ ¬ (eval c x).Dom) :=
  ⟨computable_test (computable_survives c x), zero_iff_nonhalting c x, one_iff_halting c x,
    (ratios_iff_grh _).trans (and_congr Iff.rfl (survives_iff c x))⟩

end M149.ComputationalTransfer

#print axioms M149.ComputationalTransfer.primrec_U
#print axioms M149.ComputationalTransfer.program_test_computable
#print axioms M149.ComputationalTransfer.checks_iff_comparisons
#print axioms M149.ComputationalTransfer.logU_two
#print axioms M149.ComputationalTransfer.limit_even
#print axioms M149.ComputationalTransfer.zero_not_re
#print axioms M149.ComputationalTransfer.no_computable_deadline
#print axioms M149.ComputationalTransfer.ratios_iff_grh_of_finite
#print axioms M149.ComputationalTransfer.ratios_iff_grh
#print axioms M149.ComputationalTransfer.main
#print axioms M149.ComputationalTransfer.predicate
#print axioms M149.ComputationalTransfer.program
