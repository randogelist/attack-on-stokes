import Spine.Bridges.QFAAdmissionConvectionReadout
import Spine.Bridges.QFAAdmissionWeightedBandEnergy
import Spine.Bridges.O3EuclideanAnnularCurl
import Spine.Bridges.O3FiniteRankTests
import Spine.Bridges.O3WindowWorkConvergence
import Spine.Bridges.O3TestRealization

/-!
# O1/M3: arbitrary-dimensional fixed Schwartz momentum tests

Reuse the O3 compact curl core and the O3 annular inverse-Fourier
reconstruction. There is no need to duplicate the planar spacetime
stream calculus in higher dimensions.

The original compact-test boundary theorem is applied to a fixed
spatial test times a smooth time bump which is identically one near
the entire closed window, including time zero when needed. The
boundary identity therefore retains the original trace at both ends.

For a sequence of compact solenoidal tests converging in Schwartz
space, use the actual O3 jet error estimate. The error majorant is
integrable by the original kinetic and weak-gradient budgets. This
passes the fixed-test boundary to each annular inverse Fourier test.
No higher Sobolev regularity of the weak path is used.

The remaining ports are L2 band density, the spectral form of the
fixed-test work, and the band-valued Bochner RHS. This is a source
candidate, not a native compilation or final certification receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.QFAAdmissionDimensionalTests

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal Interval Topology ContDiff InnerProductSpace SchwartzMap FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional
open O3MomentumLocalization O3WindowWorkConvergence O3SerrinHolder
open QFAAdmissionPlanarWork

noncomputable section

abbrev Test (d : ℕ) := 𝓢(Vec d,Vec d)

variable {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}

def frozen (v : Test d) : Velocity (d:=d) (Ω:=Vec d) := fun _ x => v x

@[simp] theorem frozen_timeJet (v : Test d) (t : ℝ) :
    timeJet (frozen v) t = 0 := by
  funext x
  simp [timeJet,frozen]

theorem frozen_spaceJet (v : Test d) (t : ℝ) (i : Fin d) :
    spaceJet (euclidean d) (frozen v) t i = fun x => dTest i v x := by
  funext x
  exact dx_dTest v i x

/-- All four fixed-test error norms are controlled by this continuous
Schwartz size; the temporal derivative is zero. -/
def jetSize (v : Test d) : ℝ :=
  ‖v.toLp 2 (volume : Measure (Vec d))‖ +
    ∑ i : Fin d, (‖(dTest i v).toLp 2 volume‖+
      SchwartzMap.seminorm ℝ 0 0 (dTest i v))

theorem jetSize_nonneg (v : Test d) : 0 ≤ jetSize v := by
  unfold jetSize
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
    add_nonneg (norm_nonneg _) (apply_nonneg _ _))

theorem jetSize_continuous (d : ℕ) : Continuous (jetSize (d:=d)) := by
  have hc : Continuous (fun v : Test d => ‖v.toLp 2 (volume : Measure (Vec d))‖) :=
    continuous_norm.comp SchwartzMap.continuous_toLp
  have hp : Continuous (fun v : Test d => SchwartzMap.seminorm ℝ 0 0 v) :=
    (schwartz_withSeminorms ℝ (Vec d) (Vec d)).continuous_seminorm (0,0)
  unfold jetSize
  exact hc.add (continuous_finsetSum _ (fun i _ =>
    (hc.comp (dTest i).continuous).add (hp.comp (dTest i).continuous)))

@[simp] theorem jetSize_zero (d : ℕ) : jetSize (0 : Test d)=0 := by
  simp [jetSize]

theorem jetSize_trace (v : Test d) :
    ‖v.toLp 2 (volume : Measure (Vec d))‖ ≤ jetSize v := by
  unfold jetSize
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    add_nonneg (norm_nonneg _) (apply_nonneg _ _))

theorem jetSize_derivative (v : Test d) (i : Fin d) :
    ‖(dTest i v).toLp 2 (volume : Measure (Vec d))‖+
      SchwartzMap.seminorm ℝ 0 0 (dTest i v) ≤ jetSize v := by
  have h := Finset.single_le_sum
    (f:=fun i : Fin d => ‖(dTest i v).toLp 2 (volume : Measure (Vec d))‖+
      SchwartzMap.seminorm ℝ 0 0 (dTest i v))
    (fun j _ => add_nonneg (norm_nonneg _) (apply_nonneg _ _))
    (Finset.mem_univ i)
  exact h.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- The actual L2 seminorm used by the O3 convergence estimate. -/
private theorem N_schwartz (v : Test d) :
    N (volume : Measure (Vec d)) 2 (fun x => v x) =
      ‖v.toLp 2 (volume : Measure (Vec d))‖ :=
  (SchwartzMap.norm_toLp (f:=v)).symm

theorem frozen_slice (v : Test d) (t : ℝ) :
    Slice (euclidean d) (frozen v) t := by
  refine ⟨v.memLp 2 volume, ?_, ?_, jetSize v, jetSize_nonneg v, ?_⟩
  · rw [frozen_timeJet]
    exact MemLp.zero
  · intro i
    rw [frozen_spaceJet]
    exact (dTest i v).memLp 2 volume
  · intro i x
    rw [frozen_spaceJet]
    exact (SchwartzMap.norm_le_seminorm ℝ (dTest i v) x).trans
      ((le_add_of_nonneg_left (norm_nonneg ((dTest i v).toLp 2 volume))).trans
        (jetSize_derivative v i))

theorem frozen_error (v w : Test d) (t : ℝ) :
    SmallError (euclidean d) (frozen v) (frozen w) t (jetSize (v-w)) := by
  constructor
  · change N volume 2 (fun x => (v-w) x) ≤ jetSize (v-w)
    rw [N_schwartz]
    exact jetSize_trace _
  · simp only [frozen_timeJet,Pi.zero_apply,sub_self]
    simpa [N] using jetSize_nonneg (v-w)
  · intro i
    rw [frozen_spaceJet,frozen_spaceJet]
    change N volume 2 (fun x => (dTest i v) x-(dTest i w) x) ≤ jetSize (v-w)
    have h : (fun x => (dTest i v) x-(dTest i w) x) =
        fun x => dTest i (v-w) x := by
      funext x
      rw [map_sub,SchwartzMap.sub_apply]
    rw [h,N_schwartz]
    exact (le_add_of_nonneg_right (apply_nonneg
      (SchwartzMap.seminorm ℝ 0 0) (dTest i (v-w)))).trans
        (jetSize_derivative (v-w) i)
  · intro i x
    rw [frozen_spaceJet,frozen_spaceJet]
    have h : (dTest i v) x-(dTest i w) x = dTest i (v-w) x := by
      rw [map_sub,SchwartzMap.sub_apply]
    rw [h]
    exact (SchwartzMap.norm_le_seminorm ℝ (dTest i (v-w)) x).trans
      ((le_add_of_nonneg_left (norm_nonneg ((dTest i (v-w)).toLp 2 volume))).trans
        (jetSize_derivative (v-w) i))

def fixedPair (p : LHPath (euclidean d) ν a) (v : Test d) (t : ℝ) : ℝ :=
  pairing (euclidean d) p.2.raw (frozen v) t

def fixedWork (p : LHPath (euclidean d) ν a) (v : Test d) (t : ℝ) : ℝ :=
  work (euclidean d) ν p.2.raw p.2.grad (frozen v) t

theorem fixedPair_readout (p : LHPath (euclidean d) ν a) (v : Test d)
    {t : ℝ} (ht : 0 ≤ t) :
    fixedPair p v t = ⟪p.1 t,v.toLp 2 (volume : Measure (Vec d))⟫_ℝ := by
  unfold fixedPair pairing pairingDensity frozen
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht,v.coeFn_toLp 2 volume] with x hx hv
  rw [hx,hv]

/-- The compact geometry and the native physical energy witness
supply all prerequisites of the original boundary theorem. -/
theorem native_pairing_regular (p : LHPath (euclidean d) ν a) (hν : 0 < ν) :
    PairingRegularity (euclidean d) p.2 := by
  letI : SFinite (euclidean d).μ := by
    change SFinite (volume : Measure (Vec d)); infer_instance
  letI : IsFiniteMeasureOnCompacts (euclidean d).μ := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Vec d)); infer_instance
  exact O3CompactPairingBounds.regular_pairings_of_test_bounds
    (euclidean d) p.2 hν (O3TestRealization.inputs_of_jets (euclidean d) p.2
      (fun _ hp => O3TestGeometry.euclidean_compactJets d hp))

/-- A fixed compact spatial test can be used on any closed
nonnegative time window by inserting a bump equal to one nearby. -/
theorem compact_fixed_boundary (p : LHPath (euclidean d) ν a) (hν : 0 < ν)
    (v : Test d) (hv : test (euclidean d) v)
    (hdiv : ∀ x : Vec d, ∑ i : Fin d, dx (euclidean d) v i x i = 0)
    {s T : ℝ} (hs : 0 ≤ s) (hst : s ≤ T) :
    IntegrableOn (fixedWork p v) (Icc s T) ∧
      (∫ t in Icc s T,fixedWork p v t)=fixedPair p v T-fixedPair p v s := by
  let c : ℝ := (s+T)/2
  let chi : ContDiffBump c :=
    ⟨(T-s)/2+1,(T-s)/2+2,by linarith,by linarith⟩
  let b : Velocity (d:=d) (Ω:=Vec d) := fun t x => chi t • v x
  have hb : weakTest (euclidean d) b :=
    O3FiniteRankTests.separated_test (euclidean d) chi v
      chi.contDiff chi.hasCompactSupport hv hdiv
  have R := native_pairing_regular p hν
  have eq (t : ℝ) (ht : t ∈ Icc s T) : b t=v := by
    have one : chi t=1 := chi.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      dsimp [chi,c]
      constructor <;> linarith [ht.1,ht.2])
    funext x
    simp [b,one]
  have dt (t : ℝ) (ht : t ∈ Icc s T) (x : Vec d) :
      deriv (fun r => b r x) t=0 := by
    have one : (fun r : ℝ => chi r)=ᶠ[𝓝 t] 1 := by
      apply chi.eventuallyEq_one_of_mem_ball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      dsimp [chi,c]
      constructor <;> linarith [ht.1,ht.2]
    have H : (fun r => b r x)=ᶠ[𝓝 t] (fun _ => v x) := by
      filter_upwards [one] with r hr
      simp [b,hr]
    rw [H.deriv_eq,deriv_const]
  have ep (t : ℝ) (ht : t ∈ Icc s T) :
      pairing (euclidean d) p.2.raw b t=fixedPair p v t := by
    simp [fixedPair,pairing,pairingDensity,frozen,eq t ht]
  have ew (t : ℝ) (ht : t ∈ Icc s T) :
      work (euclidean d) ν p.2.raw p.2.grad b t=fixedWork p v t := by
    unfold work fixedWork momentumDensity
    apply integral_congr
    intro x
    simp [dt t ht,eq t ht,frozen]
  have hi := (R.timeWork b hb T (hs.trans hst)).mono_set (Icc_subset_Icc_left hs)
  have he : work (euclidean d) ν p.2.raw p.2.grad b =ᵐ[volume.restrict (Icc s T)]
      fixedWork p v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ew t ht
  refine ⟨hi.congr he,?_⟩
  have H := physical_boundary (euclidean d) (fun x => by simp [euclidean])
    p.2 R hb hs hst
  rw [integral_congr_ae he,ep T ⟨hst,le_rfl⟩,ep s ⟨le_rfl,hst⟩] at H
  exact H

/-- Pass to a genuine Schwartz limit of compact solenoidal fields.
Only the supplied spatial approximation is used; the reference
test is not required to be an NSE solution or an energy path. -/
theorem fixed_boundary_of_approx (p : LHPath (euclidean d) ν a)
    (hν : 0 < ν) (v : Test d) (z : ℕ → Test d)
    (hz : ∀ n, test (euclidean d) (z n) ∧
      ∀ x : Vec d, ∑ i : Fin d, dx (euclidean d) (z n) i x i=0)
    (hlim : Tendsto z atTop (𝓝 v))
    {s T : ℝ} (hs : 0 ≤ s) (hst : s ≤ T) :
    (∫ t in Icc s T,fixedWork p v t)=fixedPair p v T-fixedPair p v s := by
  let μ := volume.restrict (Icc s T)
  let W (n : ℕ) := fixedWork p (z n)
  let F := fixedWork p v
  let M := majorant (euclidean d) p.2
  let e (n : ℕ) := jetSize (z n-v)
  have elim : Tendsto e atTop (𝓝 0) := by
    have h := (jetSize_continuous d).continuousAt.tendsto.comp
      (hlim.sub tendsto_const_nhds)
    simpa [e] using h
  have good : ∀ᵐ t ∂μ,t ∈ Icc s T ∧
      ∀ i,MemLp (p.2.grad t i) 2 (volume : Measure (Vec d)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=s) (b:=T)),
      p.2.gradient.filter_mono (ae_mono (Measure.restrict_mono
        (show Icc s T ⊆ Ici 0 from fun _ ht => hs.trans ht.1) le_rfl))]
      with t ht hg
    exact ⟨ht,hg.1⟩
  have point (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T)
      (hg : ∀ i,MemLp (p.2.grad t i) 2 (volume : Measure (Vec d))) :
      ‖W n t-F t‖ ≤ e n*M t :=
    work_error (euclidean d) p.2 hν (hs.trans ht.1)
      (jetSize_nonneg _) (frozen (z n)) (frozen v)
      (frozen_slice _ _) (frozen_slice _ _) (frozen_error _ _ _) hg
  have hi (n : ℕ) := (compact_fixed_boundary p hν (z n)
    (hz n).1 (hz n).2 hs hst).1
  have ecap : ∀ᶠ n : ℕ in atTop,e n ≤ 1 :=
    (elim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  let B (t : ℝ) := ‖W 0 t‖+(1+e 0)*M t
  have hB : Integrable B μ :=
    (hi 0).norm.add ((majorant_integrable (euclidean d) p.2 hs hst).const_mul _)
  have lim : Tendsto (fun n => ∫ t,W n t ∂μ) atTop (𝓝 (∫ t,F t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun n => (hi n).aestronglyMeasurable) _ hB
    · filter_upwards [ecap] with n hn
      filter_upwards [good] with t ht
      have h1 := point n t ht.1 ht.2
      have h0 := point 0 t ht.1 ht.2
      have hM := majorant_nonneg (euclidean d) p.2 hν.le t
      have H := norm_add_le (W n t-F t) (F t-W 0 t)
      rw [sub_add_sub_cancel,norm_sub_rev (F t) (W 0 t)] at H
      have H' := norm_add_le (W n t-W 0 t) (W 0 t)
      rw [sub_add_cancel] at H'
      dsimp [B]
      nlinarith only [H,H',h1,h0,mul_le_mul_of_nonneg_right hn hM]
    · filter_upwards [good] with t ht
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => point n t ht.1 ht.2)
        (by simpa using elim.mul_const (M t))
  have trace (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n => fixedPair p (z n) t) atTop (𝓝 (fixedPair p v t)) := by
    simp_rw [fixedPair_readout p _ ht]
    exact ((innerSL ℝ (p.1 t)).continuous.comp
      SchwartzMap.continuous_toLp).continuousAt.tendsto.comp hlim
  have rhs := (trace T (hs.trans hst)).sub (trace s hs)
  have eq (n : ℕ) : (∫ t,W n t ∂μ)=
      fixedPair p (z n) T-fixedPair p (z n) s :=
    (compact_fixed_boundary p hν (z n) (hz n).1 (hz n).2 hs hst).2
  exact tendsto_nhds_unique lim (rhs.congr (fun n => (eq n).symm))

/-- The actual real inverse transform of a transverse compact
annular Schwartz spectrum is a valid fixed momentum direction
in arbitrary finite dimension. -/
theorem annular_fixed_boundary (p : LHPath (euclidean d) ν a) (hν : 0 < ν)
    (g : Fin d → 𝓢(Vec d,ℂ))
    (hc : ∀ i,HasCompactSupport (g i : Vec d → ℂ))
    (h0 : ∀ i,g i =ᶠ[𝓝 (0 : Vec d)] (fun _ => (0:ℂ)))
    (transverse : ∀ ξ,∑ j : Fin d,(ξ j:ℂ)*g j ξ=0) :
    ∃ v : Test d, (∀ x i,v x i=((𝓕⁻ (g i)) x).re) ∧
      ∀ s T : ℝ,0≤s → s≤T →
        (∫ t in Icc s T,fixedWork p v t)=fixedPair p v T-fixedPair p v s := by
  obtain ⟨v,z,hv,hz,hlim⟩ :=
    O3EuclideanAnnularCurl.annular_inverse_test_approximation g hc h0 transverse
  exact ⟨v,hv,fun s T hs hst =>
    fixed_boundary_of_approx p hν v z hz hlim hs hst⟩

#check @native_pairing_regular
#check @compact_fixed_boundary
#check @fixed_boundary_of_approx
#check @annular_fixed_boundary

end
end AttackOnStokes.Bridges.QFAAdmissionDimensionalTests
