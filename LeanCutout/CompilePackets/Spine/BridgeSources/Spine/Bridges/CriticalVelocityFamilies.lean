import Spine.Bridges.CriticalVelocityContinuity
import Spine.Bridges.CriticalSpatialSynthesis

namespace AttackOnStokes.Bridges.CriticalVelocityFamilies

open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalLifetime
open CriticalVelocityIntegrability CriticalVelocityContinuity
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1100000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def zeroExtend (f : Lattice d → E) (k : Fin d → ℤ) : E :=
  if hk : k = 0 then 0 else f ⟨k,hk⟩

private theorem extended_mem (v : Lp E 1 (Measure.count : Measure (Lattice d))) :
    MemLp (zeroExtend (v : Lattice d → E)) 1 Measure.count := by
  apply memLp_one_iff_integrable.mpr
  apply integrable_full_lattice _ (by simp [zeroExtend])
  apply (L1.integrable_coeFn v).congr
  exact .of_forall fun k => by simp [zeroExtend,k.2]

private def extend1 (v : Lp E 1 (Measure.count : Measure (Lattice d))) :
    Lp E 1 (Measure.count : Measure (Fin d → ℤ)) := (extended_mem v).toLp _

private theorem extend1_apply (v : Lp E 1 (Measure.count : Measure (Lattice d))) (k : Fin d → ℤ) :
    extend1 v k = zeroExtend v k :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp (extended_mem v)) k

/-- Zero extension is an actual real-linear isometry from the mean-zero
frequency space into the full lattice L¹ space used for convolution. -/
def extendL1 [NormedSpace ℝ E] :
    Lp E 1 (Measure.count : Measure (Lattice d)) →ₗᵢ[ℝ] Lp E 1 (Measure.count : Measure (Fin d → ℤ)) where
  toFun := extend1
  map_add' v w := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    rw [extend1_apply, Measure.ae_count_iff.mp (Lp.coeFn_add (extend1 v) (extend1 w)) k]
    change zeroExtend _ k = extend1 v k + extend1 w k
    rw [extend1_apply,extend1_apply]
    by_cases hk : k = 0
    · simp [zeroExtend,hk]
    · simpa only [zeroExtend, dif_neg hk, Pi.add_apply] using
        Measure.ae_count_iff.mp (Lp.coeFn_add v w) ⟨k,hk⟩
  map_smul' c v := by
    apply Lp.ext
    apply Measure.ae_count_iff.mpr
    intro k
    change extend1 (c • v) k = (c • extend1 v) k
    rw [extend1_apply, Measure.ae_count_iff.mp (Lp.coeFn_smul c (extend1 v)) k]
    change zeroExtend _ k = c • extend1 v k
    rw [extend1_apply]
    by_cases hk : k = 0
    · simp [zeroExtend,hk]
    · simpa only [zeroExtend,dif_neg hk,Pi.smul_apply] using
        Measure.ae_count_iff.mp (Lp.coeFn_smul c v) ⟨k,hk⟩
  norm_map' v := by
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm]
    apply congrArg ENNReal.toReal
    have zero : ‖extend1 v (0 : Fin d → ℤ)‖ₑ = 0 := by simp [extend1_apply,zeroExtend]
    apply (SpatialFlux.Periodic.omit_zero (fun k => ‖extend1 v k‖ₑ) zero).trans
    apply lintegral_congr
    intro k
    simp [extend1_apply,zeroExtend,k.2]

theorem extendL1_apply [NormedSpace ℝ E] (v : Lp E 1 (Measure.count : Measure (Lattice d))) (k : Fin d → ℤ) :
    extendL1 v k = zeroExtend v k := extend1_apply v k

/-- Lift an entire continuous weighted Fourier curve with a common bound,
including its every-time frequency identity, to the full lattice. -/
theorem full {a b : ℝ} {f : ℝ → Lattice d → Velocity d} (h : UniformL1 Measure.count a b f) :
    UniformL1 Measure.count a b (fun t => zeroExtend (f t)) := by
  obtain ⟨v,C,hv,rep⟩ := h
  refine ⟨fun t => extendL1 (v t),C,extendL1.continuous.comp hv,?_⟩
  intro t
  refine ⟨(extendL1.norm_map (v t)).trans_le (rep t).1,?_⟩
  apply Measure.ae_count_iff.mpr
  intro k
  rw [extendL1_apply]
  by_cases hk : k = 0
  · simp [zeroExtend,hk]
  · simpa only [zeroExtend, dif_neg hk] using Measure.ae_count_iff.mp (rep t).2 ⟨k,hk⟩

/-- Compact-time weighted L¹ representatives for the Euclidean velocity
under the physical small-data assumption. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) (j : ℕ) :
    UniformL1 volume δ T (fun t ξ => (1+‖ξ‖)^j • coefficients _ ((n:ℝ)/2)
      (velocity _ true (SpatialFlux.Euclidean.B n) hν a t) ξ) :=
  CriticalVelocityContinuity.euclidean _ (CriticalPositiveContinuity.euclidean n hν a small hd hle)
    _ (by positivity) j

/-- On the full periodic lattice including zero, the true velocity has an
L¹-continuous, uniformly bounded representative at every polynomial weight. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) (j : ℕ) :
    UniformL1 Measure.count δ T (fun t k => (1+‖latticeFrequency k‖)^j •
      CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t) k) := by
  let u := velocity _ true (SpatialFlux.Periodic.B n false) hν a
  obtain ⟨v,C,cv,rep⟩ := full (CriticalVelocityContinuity.periodic_sub false u
    (CriticalPositiveContinuity.periodic n hν a small hd hle) ((n:ℝ)/2) (by positivity) j)
  refine ⟨v,C,cv,fun t => ⟨(rep t).1,?_⟩⟩
  apply (rep t).2.trans
  apply Filter.Eventually.of_forall
  intro k
  by_cases hk : k = 0 <;> simp [zeroExtend,CriticalSpatialSynthesis.periodicCoefficients,hk,u]

#print axioms extendL1
#print axioms full
#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalVelocityFamilies
