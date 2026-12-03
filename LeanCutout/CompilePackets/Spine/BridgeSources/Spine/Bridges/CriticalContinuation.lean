import Spine.Bridges.CriticalLocalEquation
import Spine.Bridges.CriticalRestriction
import Spine.Bridges.CriticalExtension
import Spine.Bridges.CriticalInhomogeneous
import Spine.Bridges.CriticalDomainBudget

namespace AttackOnStokes.Bridges.CriticalContinuation
open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalGraphBudget CriticalEndpoint
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2500000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
variable (B : H M →L[ℝ] H M →L[ℝ] H M)

/-- Restrict the local fixed point to its own existence interval. This gives
a restart at every trace for the signed physical equation. -/
theorem localStart {T ν c : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (emb : GraphData.Bounded M b hT hν c) (hc : 0 ≤ c) :
    LocalStart M b (-B) ν hν := by
  intro a
  obtain ⟨S, hS, x, hi, hx⟩ := CriticalLocal.extract_prefix (J M)
    (fun u v => v + ν • D M b u = -B (SpectralInterpolation.middle M u) (SpectralInterpolation.middle M u))
    hT a (CriticalLocal.on_prefix M hT hν emb hc B a)
  exact ⟨S, hS.1, x, hi, (solves_iff M b (-B) hS.1 hν x).mpr hx⟩

/-- The kinetic energy and the homogeneous quartic budget on actual solution
slabs provide the inhomogeneous integrability required to cross a finite cap. -/
theorem extend_of_estimates (k : ℕ) {T ν C : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (a : H M) (u q : ℝ → H M) (p : prefixes M b (-B) hν T a u q)
    (start : LocalStart M b (-B) ν hν)
    (budget : ∀ S, ∀ hS : 0 < S, S < T → ∀ x : Slab M S, x.1.1 = a →
      localEquation M b x B (ν := ν) → CriticalDomainBudget.Estimates M k b C hS x (ν := ν)) :
    Longer M b (-B) T ν hν a u := by
  apply strict_extension M b (-B) hT hν a u q _ p start
  let m := ‖Q (physical M b) k a‖
  apply CriticalInhomogeneous.criterion M b hT hν p k
    (E := ‖Q (CriticalMetric.kinetic M) k a‖^2) (C := m^4/(2*(ν-C*m)))
  · intro t ht
    obtain ⟨S, htS, hST⟩ := exists_between ht.2
    have hS : 0 < S := ht.1.trans_lt htS
    obtain ⟨x, hi, hx, tr, _⟩ := p S hS hST
    have h := (budget S hS hST x hi ((solves_iff M b (-B) hS hν x).mp hx) t ⟨ht.1,htS.le⟩).1
    have hd : 0 ≤ ∫ r in Icc 0 t, magnitude M (CriticalMetric.kinetic M) k b (x.1.2.1 r) :=
      integral_nonneg (fun _ => sq_nonneg _)
    change ‖Q _ k (trace M hS x t)‖^2 + _ = ‖Q _ k x.1.1‖^2 at h
    rw [tr ⟨ht.1,htS.le⟩, hi] at h
    linarith [mul_nonneg (show 0 ≤ 2*ν by positivity) hd]
  · intro S hS
    obtain ⟨x, hi, hx, _, middle⟩ := p S hS.1 hS.2
    have h := (budget S hS.1 hS.2 x hi ((solves_iff M b (-B) hS.1 hν x).mp hx)
      S ⟨hS.1.le, le_rfl⟩).2.2
    have eq : (fun r => ‖CriticalGraphAction.Z M b k (x.1.2.1 r)‖^4) =ᵐ[volume.restrict (Icc 0 S)]
        (fun r => ‖Q (physical M b) (k+1) (q r)‖^4) := by
      filter_upwards [middle] with r hr
      exact congrArg (fun z => ‖Q (physical M b) (k+1) z‖^4) hr
    unfold IntegrableOn
    rw [Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Icc (a:=0) (b:=S))]
    refine ⟨h.1.congr eq, ?_⟩
    rw [← integral_congr_ae eq]
    simpa only [CriticalGraphBudget.μ, hi, m] using h.2

/-- Euclidean small homogeneous data, with unrestricted kinetic norm, extend
the same critical trace strictly beyond every finite cap of compatible prefixes. -/
theorem euclidean (k : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (a : H (CriticalEuclidean.M k)) (u q : ℝ → H (CriticalEuclidean.M k))
    (small : CriticalDomainBudget.euclideanD k * ‖Q (physical _ true) k a‖ < ν)
    (p : prefixes _ true (-(SpatialFlux.Euclidean.B k)) hν T a u q) :
    Longer _ true (-(SpatialFlux.Euclidean.B k)) T ν hν a u := by
  apply extend_of_estimates _ true _ k hT hν a u q p
  · apply localStart _ true _ hT hν (CriticalDuhamel.Euclidean.embedding k hT hν)
    unfold CriticalDuhamel.Euclidean.constant
    positivity
  · intro S hS _ x hi hx
    apply CriticalDomainBudget.euclidean k hS x hx
    simpa only [CriticalGraphBudget.μ, hi, Bool.not_false] using small

/-- The identical finite-cap continuation holds on the mean-zero torus,
using its native convection and the periodic critical budget. -/
theorem periodic (k : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (a : H (CriticalPeriodic.M k false)) (u q : ℝ → H (CriticalPeriodic.M k false))
    (small : CriticalDomainBudget.periodicD k * ‖Q (physical _ true) k a‖ < ν)
    (p : prefixes _ true (-(SpatialFlux.Periodic.B k false)) hν T a u q) :
    Longer _ true (-(SpatialFlux.Periodic.B k false)) T ν hν a u := by
  apply extend_of_estimates _ true _ k hT hν a u q p
  · apply localStart _ true _ hT hν (CriticalDuhamel.Periodic.embedding k false hT hν)
    unfold CriticalDuhamel.Periodic.constant
    positivity
  · intro S hS _ x hi hx
    apply CriticalDomainBudget.periodic k false hS x hx
    simpa only [CriticalGraphBudget.μ, hi, Bool.not_false] using small

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalContinuation
