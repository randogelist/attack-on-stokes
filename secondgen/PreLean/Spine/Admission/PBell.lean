import PreLean.Spine.Admission.PFunctional
import PreLean.Foundations.A2BellJets

/-!
# Bell jets of the linear tangent pairing

The evaluated gradient stays fixed while the tangent varies. Differentiating
the nonlinear polynomial along a curve would also differentiate the gradient.
-/

namespace Secondgen.Admission

open Secondgen.Foundations

/-- A2 evaluates the jets of each local exponential chart on the finite support. -/
theorem PFunctional_bell_jet (I : Finset Index) (p : Poly)
    {f g : Index → ℂ → ℂ} {z : ℂ}
    (hchart : ∀ i ∈ I, A2.LocalLogChart (f i) (g i) z)
    (hg : ∀ i ∈ I, ∀ n : ℕ, ContDiffAt ℂ n (g i) z) (m : ℕ) :
    PFunctional I p (fun i => iteratedDeriv m (f i) z) =
      ∑ i ∈ I, gradient p i * (f i z *
        (A2.canonicalEvaluation (fun j => iteratedDeriv (j + 1) (g i) z)).evaluate
          (A2.canonicalBell m)) := by
  unfold PFunctional
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun w : ℂ => gradient p i * w)
    (A2.canonical_bell_jet (hchart i hi) (hg i hi) m)

/-- Differentiation commutes with the fixed finite linear pairing. -/
theorem iteratedDeriv_PFunctional (I : Finset Index) (p : Poly)
    {f : Index → ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : ∀ i ∈ I, ContDiffAt ℂ m (f i) z) :
    iteratedDeriv m (fun w => PFunctional I p (fun i => f i w)) z =
      PFunctional I p (fun i => iteratedDeriv m (f i) z) := by
  have hs : ∀ i ∈ I, ContDiffAt ℂ m (fun w => gradient p i * f i w) z :=
    fun i hi => contDiffAt_const.mul (hf i hi)
  unfold PFunctional
  rw [iteratedDeriv_fun_sum (f := fun i w => gradient p i * f i w) hs]
  apply Finset.sum_congr rfl
  intro i hi
  exact iteratedDeriv_const_mul (gradient p i) (hf i hi)

/-- The chart hypotheses suffice to compute every derivative of the pairing curve. -/
theorem iteratedDeriv_PFunctional_bell (I : Finset Index) (p : Poly)
    {f g : Index → ℂ → ℂ} {z : ℂ}
    (hchart : ∀ i ∈ I, A2.LocalLogChart (f i) (g i) z)
    (hg : ∀ i ∈ I, ∀ n : ℕ, ContDiffAt ℂ n (g i) z) (m : ℕ) :
    iteratedDeriv m (fun w => PFunctional I p (fun i => f i w)) z =
      ∑ i ∈ I, gradient p i * (f i z *
        (A2.canonicalEvaluation (fun j => iteratedDeriv (j + 1) (g i) z)).evaluate
          (A2.canonicalBell m)) := by
  have hf : ∀ i ∈ I, ContDiffAt ℂ m (f i) z := by
    intro i hi
    obtain ⟨U, hU, hz, he⟩ := hchart i hi
    apply (hg i hi m).cexp.congr_of_eventuallyEq
    exact Filter.eventually_of_mem (hU.mem_nhds hz) he
  exact (iteratedDeriv_PFunctional I p hf).trans (PFunctional_bell_jet I p hchart hg m)

end Secondgen.Admission
