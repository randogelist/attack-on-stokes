import M149.ComputationalTransfer.Spine.Machines

/-!
For a fixed input there is no computable stage, even depending on the code,
after which every halting program must always give a signal above 1/2.
Only a finite test of the clock is used in the reduction to nonhalting.
-/
set_option autoImplicit false
open Filter
open scoped Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

namespace M149.ComputationalTransfer

theorem no_computable_deadline_of_growth
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (x : ℕ) :
    ¬ ∃ d : Code → ℕ, Computable d ∧
        ∀ c : Code, (eval c x).Dom → ∀ n : ℕ, d c ≤ n →
          (1:ℝ)/2 < signal (survives c x) (2*n) := by
  rintro ⟨d, hd, hbound⟩
  let good : ℕ → Bool := fun _ => true
  have hz := (signal_even_zero_iff hU good).mpr (fun _ => rfl)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.1 hz).2 ((1:ℝ)/2) (by norm_num))
  let m (c : Code) := 2 * (d c + N)
  let t (c : Code) := m c * (m c + 2)
  have hm : Computable m :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp hd (Computable.const N))
  have ht : Computable t :=
    Primrec.nat_mul.to_comp.comp hm (Primrec.nat_add.to_comp.comp hm (Computable.const 2))
  have hc : Computable (fun c : Code => cap (survives c x) (t c)) :=
    (computable_cap₂ computable_survival_family).comp
      (Computable.id.pair (Computable.const x)) ht
  have hdec : ComputablePred (fun c : Code => cap (survives c x) (t c) = t c) :=
    Computable.computablePred (Primrec.eq.decide.to_comp.comp hc ht)
  apply ComputablePred.halting_problem_not_re x
  refine hdec.to_re.of_eq ?_
  intro c
  constructor
  · intro he hh
    have hg : cap good (t c) = t c := cap_of_all (P := good) (fun _ => rfl) (t c)
    have same : signal (survives c x) (m c) = signal good (m c) := by
      have hcap : cap (survives c x) (m c * (m c + 2)) =
          cap good (m c * (m c + 2)) := he.trans hg.symm
      unfold signal ratio
      rw [hcap]
    have hhigh : (1:ℝ)/2 < signal (survives c x) (m c) :=
      hbound c hh (d c + N) (by omega)
    have hlow : signal good (m c) < (1:ℝ)/2 := hN (d c + N) (by omega)
    rw [same] at hhigh
    exact (not_lt_of_ge hlow.le) hhigh
  · intro h
    exact cap_of_all ((survives_iff c x).mpr h) _

end M149.ComputationalTransfer
