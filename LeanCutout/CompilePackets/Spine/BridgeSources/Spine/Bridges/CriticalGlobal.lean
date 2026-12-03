import Spine.Bridges.CriticalLifetime
import Spine.Bridges.CriticalContinuation

namespace AttackOnStokes.Bridges.CriticalGlobal
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalEndpoint CriticalMetric CriticalGraphBudget CriticalLifetime
open scoped ENNReal Interval Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2400000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
variable (B : H M →L[ℝ] H M →L[ℝ] H M) (k : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H M)

/-- One critical graph trace for every finite time, and the homogeneous
quartic bound on its own middle field over the entire half-line. -/
def Conclusion (C : ℝ) :=
  let u := velocity M b B hν a
  let q := middleField M b B hν a
  let f := fun t => ‖Q (physical M b) (k+1) (q t)‖^4
  let m := ‖Q (physical M b) k a‖
  (∀ T, 0<T → ∃ x : Slab M T, ∃ hT : 0<T, x.1.1=a ∧ solves M b (-B) hT hν x ∧
    EqOn (trace M hT x) u (Icc 0 T) ∧ (mid M x =ᵐ[volume.restrict (Icc 0 T)] q) ∧
    CriticalDomainBudget.Estimates M k b C hT x (ν := ν)) ∧
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) ≤ m^4/(2*(ν-C*m))

private theorem global_bound {f : ℝ → ℝ} {K : ℝ} (pos : ∀ t, 0 ≤ f t)
    (bounds : ∀ T, 0 < T → IntegrableOn f (Icc 0 T) ∧ (∫ t in Icc 0 T, f t) ≤ K) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) ≤ K := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have cov : AECover μ atTop (fun t : ℝ => Iic t) := aecover_Iic tendsto_id
  have res (t : ℝ) : μ.restrict (Iic t) = volume.restrict (Icc 0 t) := by
    change (volume.restrict (Ioi (0:ℝ))).restrict (Iic t) = _
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic, Measure.restrict_congr_set (μ:=volume) Ioc_ae_eq_Icc]
  have hi {T : ℝ} (hp : 0<T) : IntegrableOn f (Iic T) μ := by
    unfold IntegrableOn; rw [res]; exact (bounds T hp).1
  have hb : ∀ᶠ T in atTop, (∫ r in Iic T, f r ∂μ) ≤ K := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hp
    rw [res]; exact (bounds T hp).2
  have int : Integrable f μ := cov.integrable_of_integral_bounded_of_nonneg_ae K
    (fun t => (hi (T:=max t 1) (zero_lt_one.trans_le (le_max_right _ _))).mono_set (Iic_subset_Iic.mpr (le_max_left _ _)))
    (.of_forall pos) hb
  exact ⟨int,le_of_tendsto (cov.integral_tendsto_of_countably_generated int) hb⟩

theorem of_budgets (emb : Embeddings M b hν) {C : ℝ}
    (budget : ∀ T, ∀ hT : 0 < T, ∀ x : Slab M T, x.1.1 = a → localEquation M b x B (ν:=ν) →
      CriticalDomainBudget.Estimates M k b C hT x (ν:=ν)) : Conclusion M b B k hν a C := by
  obtain ⟨c,e,hc⟩ := emb 1 zero_lt_one
  have start := CriticalContinuation.localStart M b B zero_lt_one hν e hc
  have all := all_horizons M b B hν a emb start (fun T hT u q p =>
    CriticalContinuation.extend_of_estimates M b B k hT hν a u q p start (fun S hS _ => budget S hS))
  have pref (T : ℝ) := prefixes_of_reaches M b B hν a emb (T:=T) (fun s hs => all s hs.1)
  have path (T : ℝ) (hT : 0<T) := pref (T+1) T hT (by linarith)
  refine ⟨fun T hT => ?_, global_bound (fun t => by positivity) (fun T hT => ?_)⟩
  · obtain ⟨x,hi,hx,tr,hq⟩ := path T hT
    exact ⟨x,hT,hi,hx,tr,hq,budget T hT x hi ((solves_iff M b (-B) hT hν x).mp hx)⟩
  · obtain ⟨x, hi, hx, _, middle⟩ := path T hT
    have est := (budget T hT x hi ((solves_iff M b (-B) hT hν x).mp hx) T ⟨hT.le,le_rfl⟩).2.2
    have eq : (fun r => ‖CriticalGraphAction.Z M b k (x.1.2.1 r)‖^4) =ᵐ[volume.restrict (Icc 0 T)]
        (fun r => ‖Q (physical M b) (k+1) (middleField M b B hν a r)‖^4) := by
      filter_upwards [middle] with t ht
      exact congrArg (fun z => ‖Q (physical M b) (k+1) z‖^4) ht
    refine ⟨est.1.congr eq, ?_⟩
    rw [← integral_congr_ae eq]
    simpa only [CriticalGraphBudget.μ, hi] using est.2

theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν) :
    Conclusion _ true (SpatialFlux.Euclidean.B n) n hν a (CriticalDomainBudget.euclideanD n) := by
  apply of_budgets
  · intro S hS
    refine ⟨_, CriticalDuhamel.Euclidean.embedding n hS hν, ?_⟩
    unfold CriticalDuhamel.Euclidean.constant; positivity
  · intro T hT x hi hx
    apply CriticalDomainBudget.euclidean n hT x hx
    simpa only [CriticalGraphBudget.μ,hi] using small

theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν) :
    Conclusion _ true (SpatialFlux.Periodic.B n false) n hν a (CriticalDomainBudget.periodicD n) := by
  apply of_budgets
  · intro S hS
    refine ⟨_, CriticalDuhamel.Periodic.embedding n false hS hν, ?_⟩
    unfold CriticalDuhamel.Periodic.constant; positivity
  · intro T hT x hi hx
    apply CriticalDomainBudget.periodic n false hT x hx
    simpa only [CriticalGraphBudget.μ,hi,Bool.not_false] using small

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalGlobal
