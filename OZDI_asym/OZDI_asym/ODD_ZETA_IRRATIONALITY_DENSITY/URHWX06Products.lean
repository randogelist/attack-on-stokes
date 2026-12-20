import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06DiskEnergy
import Mathlib.Analysis.Analytic.Constructions

/-!
# Revision 5, BX-23. Transfer of the zero-rate condition

A positive product identity up to a holomorphic unit preserves absence of
disk zeros. This yields the energy equivalence directly, without comparing
the numerical rates or synchronizing the finite tests.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

variable {S T : AutomorphicData}

/-- Use the genuine continuations. The equality is required only near zero.
Every exponent is strictly positive, so each factor detects its own zeros. -/
theorem energy_iff_product (P : PrimeCayleyContinuationInputs S)
    (Q : PrimeCayleyContinuationInputs T) (d : S.Datum)
    {ι : Type} (s : Finset ι) (e : ι → T.Datum)
    (p : ℕ) (hp : 0 < p) (q : ι → ℕ) (hq : ∀ i ∈ s, 0 < q i)
    {U : ℂ → ℂ} (ha : AnalyticOnNhd ℂ U (Metric.ball 0 1))
    (hu : ∀ w : ℂ, ‖w‖ < 1 → U w ≠ 0)
    (germ : (fun w => P.continuation.regularized d w ^ p) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => U w * ∏ i ∈ s, Q.continuation.regularized (e i) w ^ (q i))) :
    SparseEnergy (finitePrimeLaguerre S d) ↔
      ∀ i ∈ s, SparseEnergy (finitePrimeLaguerre T (e i)) := by
  classical
  have lhs : AnalyticOnNhd ℂ (fun w => P.continuation.regularized d w ^ p)
      (Metric.ball 0 1) := (P.continuation.analytic d).pow p
  have rhs : AnalyticOnNhd ℂ
      (fun w => ∏ i ∈ s, Q.continuation.regularized (e i) w ^ (q i))
      (Metric.ball 0 1) :=
    s.analyticOnNhd_fun_prod (f := fun i w => Q.continuation.regularized (e i) w ^ (q i))
      (fun i _ => (Q.continuation.analytic (e i)).pow (q i))
  have eq := lhs.eqOn_of_preconnected_of_eventuallyEq (ha.mul rhs)
    (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected
    (show (0 : ℂ) ∈ Metric.ball 0 1 by simp) germ
  have he (w : ℂ) (hw : ‖w‖ < 1) : P.continuation.regularized d w ^ p =
      U w * ∏ i ∈ s, Q.continuation.regularized (e i) w ^ (q i) :=
    eq (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  constructor
  · intro test i hi
    apply (sparseEnergy_iff_disk_nonzero Q (e i)).mpr
    intro w hw hz
    have hzero : (∏ j ∈ s, Q.continuation.regularized (e j) w ^ (q j)) = 0 := by
      apply Finset.prod_eq_zero hi
      rw [hz, zero_pow (hq i hi).ne']
    have hne := pow_ne_zero p ((sparseEnergy_iff_disk_nonzero P d).mp test w hw)
    exact hne (by rw [he w hw, hzero, mul_zero])
  · intro tests
    apply (sparseEnergy_iff_disk_nonzero P d).mpr
    intro w hw hz
    have hne : (∏ i ∈ s, Q.continuation.regularized (e i) w ^ (q i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        pow_ne_zero _ ((sparseEnergy_iff_disk_nonzero Q (e i)).mp (tests i hi) w hw)
    apply mul_ne_zero (hu w hw) hne
    rw [← he w hw, hz, zero_pow hp.ne']

end Secondgen.Admission.OddURH.WX06

end
