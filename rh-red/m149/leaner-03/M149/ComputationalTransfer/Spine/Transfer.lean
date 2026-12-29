import M149.ComputationalTransfer.Spine.Ratio
import M149.ComputationalTransfer.Spine.LogU
import M149.ComputationalTransfer.Spine.Effective
import M149.ComputationalTransfer.Spine.Deadline

/-!
Native instantiation of the full limit and the computational conclusions.
This file needs no hypothesis about GRH, no finite M149 certificate and
no import of the independent theorem claiming blank nonhalting.
-/
set_option autoImplicit false

open Filter
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

namespace M149.ComputationalTransfer

theorem limit_all (P : ℕ → Bool) : Tendsto (signal P) atTop (𝓝 (verdict P)) :=
  signal_limit logU_two P

theorem limit_even (P : ℕ → Bool) :
    Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 (verdict P)) :=
  signal_even_limit logU_two P

theorem limit_zero_iff (P : ℕ → Bool) :
    Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 0) ↔ ∀ k, P k = true :=
  signal_even_zero_iff logU_two P

theorem limit_one_iff (P : ℕ → Bool) :
    Tendsto (fun n : ℕ => signal P (2*n)) atTop (𝓝 1) ↔ ∃ k, P k = false := by
  have hv : verdict P = 1 ↔ ∃ k, P k = false := by
    rw [verdict_eq_one, not_forall]
    exact exists_congr fun k => by cases P k <;> simp
  constructor
  · intro h
    exact hv.mp (tendsto_nhds_unique (limit_even P) h)
  · intro h
    have hlim := limit_even P
    rw [hv.mpr h] at hlim
    exact hlim

/-- All arithmetic comparisons for the modified family recover a conjunction.
The original blank configuration itself carries no program parameter. -/
theorem ratios_iff_blank (P : ℕ → Bool) :
    AllRatios P ↔ (¬ M149.Halts M149.blank) ∧ ∀ k, P k = true :=
  (ratios_iff_comparisons P).trans (and_congr_left' M149.blank_iff_comparisons.symm)

theorem zero_iff_nonhalting (c : Code) (x : ℕ) :
    Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 0) ↔
      ¬ (eval c x).Dom :=
  machine_zero_iff logU_two c x

theorem one_iff_halting (c : Code) (x : ℕ) :
    Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 1) ↔
      (eval c x).Dom :=
  machine_one_iff logU_two c x

theorem zero_not_re (x : ℕ) :
    ¬ REPred (fun c : Code =>
      Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 0)) :=
  machine_zero_not_re logU_two x

theorem zero_undecidable (x : ℕ) :
    ¬ ComputablePred (fun c : Code =>
      Tendsto (fun n : ℕ => signal (survives c x) (2*n)) atTop (𝓝 0)) :=
  machine_zero_not_computable logU_two x

/-- No algorithm bounds the eventual separation even if it is given the code. -/
theorem no_computable_deadline (x : ℕ) :
    ¬ ∃ d : Code → ℕ, Computable d ∧
        ∀ c : Code, (eval c x).Dom → ∀ n : ℕ, d c ≤ n →
          (1:ℝ)/2 < signal (survives c x) (2*n) :=
  no_computable_deadline_of_growth logU_two x

end M149.ComputationalTransfer
