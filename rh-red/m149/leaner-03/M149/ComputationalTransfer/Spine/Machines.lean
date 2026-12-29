import Mathlib.Computability.Halting
import M149.ComputationalTransfer.Spine.Limit
import M149.ComputationalTransfer.Spine.Effective

set_option autoImplicit false
open Filter
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_complete evaln_sound primrec_evaln)

namespace M149.ComputationalTransfer

/-- No output was obtained at fuel bound t. Fuel is Mathlib's evaluation bound. -/
def survives (c : Code) (x t : ℕ) : Bool :=
  Bool.not (evaln t c x).isSome

/-- A single primitive recursive predicate, with the input order used by primrec_evaln. -/
theorem primrec_survives_uniform :
    Primrec (fun a : (ℕ × Code) × ℕ => survives a.1.2 a.2 a.1.1) :=
  Primrec.not.comp (Primrec.option_isSome.comp primrec_evaln)

theorem computable_survives (c : Code) (x : ℕ) : Computable (survives c x) := by
  have hi : Primrec (fun t : ℕ => ((t, c), x)) :=
    (Primrec.id.pair (Primrec.const c)).pair (Primrec.const x)
  exact (primrec_survives_uniform.comp hi).to_comp

theorem survives_iff (c : Code) (x : ℕ) :
    (∀ t, survives c x t = true) ↔ ¬ (eval c x).Dom := by
  constructor
  · intro h hd
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨t, ht⟩ := evaln_complete.mp hy
    rw [Option.mem_def] at ht
    simpa [survives, ht] using h t
  · intro h t
    unfold survives
    cases ht : evaln t c x with
    | none => rfl
    | some y =>
      have hm : y ∈ evaln t c x := by rw [Option.mem_def]; exact ht
      exact False.elim (h (Part.dom_iff_mem.mpr ⟨y, evaln_sound hm⟩))

/-- Uniformity in the program, its input, and the time bound. -/
theorem computable_survival_family :
    Computable₂ (fun z : Code × ℕ => survives z.1 z.2) := by
  apply Computable₂.mk
  have h : Primrec (fun v : (Code × ℕ) × ℕ => ((v.2, v.1.1), v.1.2)) :=
    (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)
  exact (primrec_survives_uniform.comp h).to_comp

/-- Check the pair projections while the test and the survival predicate are
abstract, so this conversion does not need to unfold either computation. -/
private theorem specialize_program_family
    (F : (ℕ → Bool) → ℕ → ℕ → Bool)
    (hF : ∀ Q : (Code × ℕ) → ℕ → Bool, Computable₂ Q →
      Computable (fun z : (Code × ℕ) × (ℕ × ℕ) => F (Q z.1) z.2.1 z.2.2))
    (S : Code → ℕ → ℕ → Bool)
    (hS : Computable₂ (fun z : Code × ℕ => S z.1 z.2)) :
    Computable (fun z : (Code × ℕ) × (ℕ × ℕ) =>
      F (S z.1.1 z.1.2) z.2.1 z.2.2) :=
  hF (fun z : Code × ℕ => S z.1 z.2) hS

theorem program_test_computable :
    Computable (fun z : (Code × ℕ) × (ℕ × ℕ) =>
      test (survives z.1.1 z.1.2) z.2.1 z.2.2) :=
  specialize_program_family test
    (fun Q hQ => computable_test_family (α := Code × ℕ) (P := Q) hQ)
    survives computable_survival_family

theorem machine_zero_iff
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (c : Code) (x : ℕ) :
    Tendsto (fun n : ℕ => signal (survives c x) (2 * n)) atTop (𝓝 0) ↔
      ¬ (eval c x).Dom :=
  (signal_even_zero_iff hU (survives c x)).trans (survives_iff c x)

theorem machine_one_iff
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (c : Code) (x : ℕ) :
    Tendsto (fun n : ℕ => signal (survives c x) (2 * n)) atTop (𝓝 1) ↔
      (eval c x).Dom := by
  have hv := signal_even_limit hU (survives c x)
  have hbit : verdict (survives c x) = 1 ↔ (eval c x).Dom := by
    rw [verdict_eq_one, survives_iff, not_not]
  constructor
  · exact fun hz => hbit.mp (tendsto_nhds_unique hv hz)
  · intro hd
    rw [hbit.mpr hd] at hv
    exact hv

/-- At any fixed input, even semideciding zero limit would semidecide nonhalting. -/
theorem machine_zero_not_re
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (x : ℕ) :
    ¬ REPred (fun c : Code =>
      Tendsto (fun n : ℕ => signal (survives c x) (2 * n)) atTop (𝓝 0)) := by
  intro h
  exact ComputablePred.halting_problem_not_re x
    (h.of_eq fun c => machine_zero_iff hU c x)

theorem machine_zero_not_computable
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (x : ℕ) :
    ¬ ComputablePred (fun c : Code =>
      Tendsto (fun n : ℕ => signal (survives c x) (2 * n)) atTop (𝓝 0)) := by
  intro h
  exact machine_zero_not_re hU x h.to_re

end M149.ComputationalTransfer
