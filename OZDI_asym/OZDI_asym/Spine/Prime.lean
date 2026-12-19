import OZDI_asym.Spine.Series
import PreLean.Spine.Admission.PRank
import FDSP2_HYPERTRANSCENDENCE.Spine.PrimeCriterion
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Complex.BigOperators

/-! Prime-row independence in the convolution algebra, before evaluation. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym

theorem prime_rows :
    LinearIndependent ℂ (fun i (p : Nat.Primes) => jetAF i p.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro I c h i hi
  have hrow (n : ℕ) (hn : Nat.Prime (n + 1)) :
      (∑ j ∈ I, c j * (GP.feature j.1 j.2 n : ℂ)) = 0 := by
    let ev : (Nat.Primes → ℂ) →+ ℂ :=
      { toFun := fun f => f ⟨n + 1, hn⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hc := congrArg ev h
    rw [map_sum, map_zero] at hc
    have hw : (GP.weight n : ℂ) *
        (∑ j ∈ I, c j * (GP.feature j.1 j.2 n : ℂ)) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl ?_) hc
      intro j _
      change (GP.weight n : ℂ) * (c j * (GP.feature j.1 j.2 n : ℂ)) =
        c j * jetAF j (n + 1)
      rw [jetAF_succ, Complex.ofReal_mul, mul_left_comm]
    exact (mul_eq_zero.mp hw).resolve_left (Complex.ofReal_ne_zero.mpr (GP.weight_pos n).ne')
  have hr := gp_separation_on I (fun j => (c j).re) {n | Nat.Prime n}
    Nat.infinite_setOfPred_prime (fun n hn => by
      simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using
        congrArg Complex.re (hrow n hn))
  have hi' := gp_separation_on I (fun j => (c j).im) {n | Nat.Prime n}
    Nat.infinite_setOfPred_prime (fun n hn => by
      simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using
        congrArg Complex.im (hrow n hn))
  exact Complex.ext (hr i hi) (hi' i hi)

theorem jetAF_independent : AlgebraicIndependent ℂ jetAF :=
  NumberTheory.FrontdoorSpecialisation2.Hyper.algebraicIndependent_of_primeCoefficients
    jetAF prime_rows

theorem exists_coefficient {P : Test} (hp : P ≠ 0) :
    ∃ n : ℕ, coefficients P (n + 1) ≠ 0 := by
  by_contra! h
  apply hp
  apply jetAF_independent.eq_zero_of_aeval_eq_zero P
  change coefficients P = 0
  apply ArithmeticFunction.ext
  intro n
  cases n with
  | zero => simp
  | succ n => exact h n

end Secondgen.Admission.OZDIAsym

end
