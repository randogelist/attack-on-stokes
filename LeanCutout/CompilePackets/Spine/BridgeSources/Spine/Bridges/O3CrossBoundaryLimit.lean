import Spine.Bridges.O3NativeProductSlices
import Spine.Bridges.O3TestRealization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# O3.4: cross testing on positive windows and the exact restart trace

Recover the cross boundary at t=0 from the actual strong initial L²
traces and the integrability of the signed relative work. Neither
the reference's time derivative nor its gradient in L∞ is assumed
integrable down to zero.

For a positive window the reference is tested through compact
solenoidal tests. The remaining approximation and spatial cancellation
are identified separately, without assuming equality of the paths.
Source candidate, uncompiled.
-/
namespace AttackOnStokes.Bridges.O3CrossBoundaryLimit

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Interval Topology
open D3_QFB.EnergyPath O3CrossEnergy O3MomentumLocalization

noncomputable section
set_option autoImplicit false

private theorem adjacent {f : ℝ → ℝ} {s T : ℝ}
    (hs : 0 ≤ s) (hT : s ≤ T) (hi : IntegrableOn f (Icc 0 T)) :
    (∫ r in Icc 0 s, f r)+(∫ r in Icc s T, f r)=
      ∫ r in Icc 0 T, f r := by
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
    (hi.mono_set (Icc_subset_Icc_right hT))
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (hi.mono_set (Icc_subset_Icc_left hs))
  simpa only [intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le (hs.trans hT),
    ← integral_Icc_eq_integral_Ioc] using
    intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- Only the combined rate needs to be integrable at the restart.
Recover the boundary at zero without assuming continuity elsewhere. -/
theorem boundary_at_zero (P R : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (trace : Tendsto P (𝓝[≥] 0) (𝓝 (P 0)))
    (int : IntegrableOn R (Icc 0 T))
    (window : ∀ s, 0 < s → s ≤ T →
      P T-P s = ∫ r in Icc s T,R r) :
    P T-P 0 = ∫ r in Icc 0 T,R r := by
  rcases hT.eq_or_lt with hz|ht
  · subst T; simp
  let l := 𝓝[>] (0:ℝ)
  have hmem : Ioc (0:ℝ) T ∈ l :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds ht))
  have le0 : l ≤ 𝓝[≥] (0:ℝ) :=
    nhdsWithin_mono _ Ioi_subset_Ici_self
  have leT : l ≤ 𝓝[Icc (0:ℝ) T] 0 := by
    change l ≤ 𝓝 (0:ℝ) ⊓ 𝓟 (Icc 0 T)
    exact le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset hmem Ioc_subset_Icc_self))
  have hprimitive : Tendsto (fun s => ∫ r in Icc 0 s,R r)
      l (𝓝 0) := by
    have H := (intervalIntegral.continuousOn_primitive_Icc int) 0 ⟨le_rfl,hT⟩
    simpa only [ContinuousWithinAt,Icc_self,integral_singleton] using H.mono_left leT
  have hleft : Tendsto (fun s => P T-P s) l (𝓝 (P T-P 0)) :=
    tendsto_const_nhds.sub (trace.mono_left le0)
  have hright : Tendsto
      (fun s => (∫ r in Icc 0 T,R r)-(∫ r in Icc 0 s,R r))
      l (𝓝 (∫ r in Icc 0 T,R r)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hprimitive
  have he : (fun s => P T-P s) =ᶠ[l]
      (fun s => (∫ r in Icc 0 T,R r)-(∫ r in Icc 0 s,R r)) := by
    filter_upwards [hmem] with s hs
    linarith only [window s hs.1 hs.2,adjacent hs.1.le hs.2 int]
  exact tendsto_nhds_unique (hleft.congr' he) hright

section Physical
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}
variable (h : Witness M nu a U) (v : Witness M nu a V)

def crossPair (_h : Witness M nu a U) (_v : Witness M nu a V) (t : ℝ) : ℝ := ⟪U t,V t⟫_ℝ

/-- b is the actual smooth positive-time representative of V, not
necessarily the particular raw representative chosen in the witness. -/
def PositiveBoundary (b : Velocity (d:=d) (Ω:=Omega)) : Prop :=
  ∀ s T : ℝ, 0 < s → s ≤ T →
    (∫ r in Icc s T,work M nu h.raw h.grad b r) =
      crossPair M h v T-crossPair M h v s

def signedRate (t : ℝ) : ℝ :=
  -relativeWork M h v t-2*nu*gradientCross M h.grad v.grad t

def PositiveCancellation (b : Velocity (d:=d) (Ω:=Omega)) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi 0),
    work M nu h.raw h.grad b r = signedRate M h v r

/-- The trace pairing of the original energy witness and a literal
physical representative agrees at every nonnegative time. -/
theorem pairing_eq_inner (b : Velocity (d:=d) (Ω:=Omega))
    (rep : ∀ t, 0 < t → (fun x => V t x) =ᵐ[M.μ] b t)
    {t : ℝ} (ht : 0 < t) :
    pairing M h.raw b t = crossPair M h v t := by
  unfold pairing pairingDensity crossPair
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.represents t ht.le,rep t ht] with x hx hy
  rw [← hx,← hy]

/-- Passing compact solenoidal tests to a reference on a positive
window requires their two trace limits and the integrated momentum
rate limit. Every test uses the original weak velocity and gradient. -/
theorem boundary_of_test_limit
    (origin : ∀ x : Omega, M.translate x 0=x)
    (R : PairingRegularity M h)
    (b : Velocity (d:=d) (Ω:=Omega))
    (rep : ∀ t, 0 < t → (fun x => V t x) =ᵐ[M.μ] b t)
    {s T : ℝ} (hs : 0 < s) (hT : s ≤ T)
    (phi : ℕ → Velocity (d:=d) (Ω:=Omega))
    (test : ∀ N, weakTest M (phi N))
    (trace : ∀ t ∈ Icc s T,
      Tendsto (fun N => pairing M h.raw (phi N) t) atTop
        (𝓝 (pairing M h.raw b t)))
    (rate : Tendsto
      (fun N => ∫ r in Icc s T,work M nu h.raw h.grad (phi N) r) atTop
      (𝓝 (∫ r in Icc s T,work M nu h.raw h.grad b r))) :
    (∫ r in Icc s T,work M nu h.raw h.grad b r) =
      crossPair M h v T-crossPair M h v s := by
  have H := (trace T ⟨hT,le_rfl⟩).sub (trace s ⟨le_rfl,hT⟩)
  have H' : Tendsto
      (fun N => ∫ r in Icc s T,work M nu h.raw h.grad (phi N) r) atTop
      (𝓝 (pairing M h.raw b T-pairing M h.raw b s)) := by
    apply H.congr'
    exact .of_forall fun N => (physical_boundary M origin h R
      (test N) hs.le hT).symm
  rw [← pairing_eq_inner M h v b rep (hs.trans_le hT),
    ← pairing_eq_inner M h v b rep hs]
  exact tendsto_nhds_unique rate H'

variable [SFinite M.μ]

/-- The previous product and absorption estimates already imply
integrability of the actual signed convection rate on closed slabs. -/
theorem signedRate_integrable (hnu : 0 < nu) (C : ℝ) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (space : SpatialEstimate M h v C F) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (signedRate M h v) (Icc 0 T) := by
  have sub : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have spatial : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      0 ≤ F r ∧ 0 ≤ ‖U r-V r‖^2 ∧
      0 ≤ gradientGap M h.grad v.grad r ∧
      |relativeWork M h v r|^4 ≤ C^4*F r*‖U r-V r‖^2*
        (gradientGap M h.grad v.grad r)^3 := by
    filter_upwards [ae_mono sub space,ae_restrict_mem (μ:=volume)
      (measurableSet_Icc (a:=0) (b:=T))] with r hr ht
    exact ⟨Fpos r ht.1,sq_nonneg _,gradientGap_nonneg M _ _ r,hr.2⟩
  have FE : IntegrableOn
      (fun r => O3SerrinAbsorption.coefficient C nu*F r*‖U r-V r‖^2)
      (Icc 0 T) := by
    apply O3SerrinAbsorption.integrable_error_work (B:=4*‖a‖^2) hnu (by positivity)
      F (fun r => ‖U r-V r‖^2) (Fint T hT)
      ((error_measurable M h v).mono_measure sub)
    · filter_upwards [spatial] with r hr using ⟨hr.1,hr.2.1⟩
    · filter_upwards [ae_restrict_mem (μ:=volume)
        (measurableSet_Icc (a:=0) (b:=T))] with r hr
      exact error_bound M h v hnu hr.1
  have hi := O3SerrinAbsorption.integrable_convection hnu F
    (fun r => ‖U r-V r‖^2) (gradientGap M h.grad v.grad)
    (relativeWork M h v) (gap_integrable M h v hT) FE
    ((O3CrossEnergy.work_measurable M h v).mono_measure sub) spatial
  exact hi.neg.sub ((cross_integrable M h v hT).const_mul (2*nu))

/-- Cross identity from actual positive-window tests and cancellation.
Strong right traces and integrability of the combined rate remove
the singular endpoint; no derivative trace at zero is required. -/
theorem cross_of_positive_windows (hnu : 0 < nu)
    (C : ℝ) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (space : SpatialEstimate M h v C F)
    (b : Velocity (d:=d) (Ω:=Omega))
    (boundary : PositiveBoundary M h v b)
    (cancel : PositiveCancellation M h v b) :
    CrossIdentity M h v := by
  intro T hT
  have tr : Tendsto (crossPair M h v) (𝓝[≥] 0)
      (𝓝 (crossPair M h v 0)) := by
    simpa only [crossPair,h.initial,v.initial] using h.initialLimit.inner v.initialLimit
  have hi := signedRate_integrable M h v hnu C F Fpos Fint space hT
  have hw (s : ℝ) (hs : 0 < s) (hst : s ≤ T) :
      crossPair M h v T-crossPair M h v s =
        ∫ r in Icc s T,signedRate M h v r := by
    rw [← boundary s T hs hst]
    apply integral_congr_ae
    exact ae_mono (Measure.restrict_mono
      (show Icc s T ⊆ Ioi 0 from fun r hr => hs.trans_le hr.1) le_rfl) cancel
  have H := boundary_at_zero (crossPair M h v) (signedRate M h v) hT tr hi hw
  have hg := cross_integrable M h v hT
  have hI : IntegrableOn (relativeWork M h v) (Icc 0 T) := by
    have hsum := hi.add (hg.const_mul (2*nu))
    have he : (fun t => signedRate M h v t +
        2*nu*gradientCross M h.grad v.grad t) =
        fun t => -relativeWork M h v t := by
      funext t; unfold signedRate; ring
    rw [he] at hsum
    simpa using hsum.neg
  unfold crossPair signedRate at H
  rw [h.initial,v.initial,real_inner_self_eq_norm_sq,
    integral_sub hI.neg (hg.const_mul (2*nu)),integral_neg,integral_const_mul] at H
  linarith only [H]

end Physical

#check @boundary_at_zero
#check @boundary_of_test_limit
#check @cross_of_positive_windows
end
end AttackOnStokes.Bridges.O3CrossBoundaryLimit
