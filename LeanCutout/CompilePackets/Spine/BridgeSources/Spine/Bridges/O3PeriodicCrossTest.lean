import Spine.Bridges.O3CrossBoundaryLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# O3.4: exact positive-window periodic cross testing

On a compact spatial domain no spatial cutoff of the reference is
necessary. A time bump which is identically one on a neighborhood
of the positive window produces an admissible compact spacetime
solenoidal test, including its exact time derivative and spatial
derivatives throughout that window.

This supplies the positive cross boundary, not the separate spatial
cancellation of its signed rate against the strong momentum equation.
The smooth reference and its physical L² readout are explicit inputs.
Source candidate, uncompiled.
-/
namespace AttackOnStokes.Bridges.O3PeriodicCrossTest

open MeasureTheory Set Filter Function Metric
open scoped ENNReal InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath O3MomentumLocalization O3CrossBoundaryLimit
open O3TestGeometry O3TestRealization O3CompactPairingBounds

noncomputable section
set_option autoImplicit false

section Cutoff
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    [TopologicalSpace Omega] [T2Space Omega] [CompactSpace Omega]
    (M : Space d Omega)

/-- Positive-time smoothness in the native translation charts.
The reference is allowed to be arbitrary at nonpositive times. -/
def PositiveSmooth (b : Velocity (d:=d) (Ω:=Omega)) : Prop :=
  ∀ x : Omega, ContDiffOn ℝ ∞
    (fun z : ℝ × Vec d => b z.1 (M.translate x z.2)) (Ioi 0 ×ˢ univ)

def PositiveDivFree (b : Velocity (d:=d) (Ω:=Omega)) : Prop :=
  ∀ t, 0 < t → ∀ x, ∑ i, dx M (b t) i x i = 0

/-- On a closed positive window, produce an actual compact
spacetime solenoidal test whose velocity and time derivative
are exactly the reference. The spatial derivatives then agree
by equality of the whole spatial slices. -/
theorem exact_window_test (b : Velocity (d:=d) (Ω:=Omega))
    (smooth : PositiveSmooth M b) (sol : PositiveDivFree M b)
    {s T : ℝ} (hs : 0 < s) (hT : s ≤ T) :
    ∃ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi ∧
      ∀ t ∈ Icc s T, phi t=b t ∧
        ∀ x, deriv (fun r => phi r x) t = deriv (fun r => b r x) t := by
  let c : ℝ := (s+T)/2
  let chi : ContDiffBump c :=
    { rIn := (T-s)/2+s/8
      rOut := (T-s)/2+s/4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let phi : Velocity (d:=d) (Ω:=Omega) := fun r x => chi r • b r x
  have zero (r : ℝ) (hr : r < s/2) : chi r=0 := by
    apply chi.zero_of_le_dist
    rw [Real.dist_eq]
    have hrc : r ≤ c := by dsimp [c]; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hrc)]
    dsimp [chi,c]
    linarith
  have one (t : ℝ) (ht : t ∈ Icc s T) : (fun r : ℝ => chi r) =ᶠ[𝓝 t] 1 := by
    apply chi.eventuallyEq_one_of_mem_ball
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [chi,c]
    constructor <;> linarith [ht.1,ht.2]
  have derivSpace (t : ℝ) (i : Fin d) (x : Omega) :
      dx M (phi t) i x = chi t • dx M (b t) i x := by
    unfold phi dx
    exact deriv_fun_const_smul_field _ _
  have compact : HasCompactSupport (Function.uncurry phi) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (x:=c) (r:=chi.rOut)).prod
        (isCompact_univ : IsCompact (univ : Set Omega)))
    intro z hz
    refine ⟨?_,mem_univ _⟩
    by_contra hn
    have hc : chi z.1=0 := chi.zero_of_le_dist
      (le_of_lt (lt_of_not_ge (fun hh => hn (mem_closedBall.mpr hh))))
    exact hz (by simp [Function.uncurry,phi,hc])
  have smoothPhi (x : Omega) :
      ContDiff ℝ ∞ (fun z : ℝ × Vec d =>
        phi z.1 (M.translate x z.2)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : 0 < z.1
    · have hmem : (Ioi (0:ℝ) ×ˢ (univ : Set (Vec d))) ∈ 𝓝 z :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩
      have hb := (smooth x).contDiffAt hmem
      exact ((chi.contDiff.comp contDiff_fst).contDiffAt.smul hb)
    · apply (contDiff_const (c:=(0 : Vec d))).contDiffAt.congr_of_eventuallyEq
      have hnear : ∀ᶠ w : ℝ × Vec d in 𝓝 z, w.1 < s/2 :=
        continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hnear] with w hw
      simp [phi,zero w.1 hw]
  have divPhi (t : ℝ) (x : Omega) : ∑ i, dx M (phi t) i x i=0 := by
    simp only [derivSpace,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
    by_cases ht : 0<t
    · rw [sol t ht x,mul_zero]
    · rw [zero t (by linarith),zero_mul]
  refine ⟨phi,⟨compact,smoothPhi,divPhi⟩,?_⟩
  intro t ht
  have hchi : chi t=1 := (one t ht).eq_of_nhds
  constructor
  · funext x
    simp [phi,hchi]
  · intro x
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [one t ht] with r hr
    simp [phi,hr]

end Cutoff

section Boundary
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    [TopologicalSpace Omega] [T2Space Omega] [CompactSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}

/-- The exact positive-window boundary follows from the native weak
momentum equation. It uses no limit of spatial Galerkin tests. -/
theorem boundary_of_compact_space
    (origin : ∀ x : Omega, M.translate x 0=x)
    (h : Witness M nu a U) (v : Witness M nu a V)
    (R : PairingRegularity M h)
    (b : Velocity (d:=d) (Ω:=Omega))
    (smooth : PositiveSmooth M b) (sol : PositiveDivFree M b)
    (rep : ∀ t, 0 < t → (fun x => V t x) =ᵐ[M.μ] b t) :
    PositiveBoundary M h v b := by
  intro s T hs hT
  obtain ⟨phi,hphi,he⟩ := exact_window_test M b smooth sol hs hT
  have boundary := physical_boundary M origin h R hphi hs.le hT
  have work_eq : (∫ r in Icc s T,work M nu h.raw h.grad phi r) =
      ∫ r in Icc s T,work M nu h.raw h.grad b r := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    unfold work momentumDensity
    simp only [(he t ht).1,(he t ht).2]
  have ps : pairing M h.raw phi s = pairing M h.raw b s := by
    unfold pairing pairingDensity
    rw [(he s ⟨le_rfl,hT⟩).1]
  have pT : pairing M h.raw phi T = pairing M h.raw b T := by
    unfold pairing pairingDensity
    rw [(he T ⟨hT,le_rfl⟩).1]
  rw [work_eq,pT,ps,
    pairing_eq_inner M h v b rep (hs.trans_le hT),
    pairing_eq_inner M h v b rep hs] at boundary
  exact boundary

end Boundary

/-- Instantiate the compact-space result on the actual native torus.
Test pairing regularity is constructed from the existing geometry
rather than required as an additional hypothesis. -/
theorem periodic_positive_boundary (d : ℕ) {nu : ℝ} (hnu : 0 < nu)
    {a : Field (periodic d)}
    {U V : ℝ → Field (periodic d)}
    (h : Witness (periodic d) nu a U)
    (v : Witness (periodic d) nu a V)
    (b : Velocity (d:=d) (Ω:=UnitAddTorus (Fin d)))
    (smooth : PositiveSmooth (periodic d) b)
    (sol : PositiveDivFree (periodic d) b)
    (rep : ∀ t, 0 < t → (fun x => V t x) =ᵐ[(periodic d).μ] b t) :
    PositiveBoundary (periodic d) h v b := by
  let M := periodic d
  letI : IsFiniteMeasure M.μ := by
    change IsFiniteMeasure (Measure.pi (fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
    infer_instance
  have I := inputs_of_jets M h (fun _ hp => periodic_compactJets d hp)
  exact boundary_of_compact_space M (origin M (periodicCover d)) h v
    (regular_pairings_of_test_bounds M h hnu I) b smooth sol rep

#check @exact_window_test
#check @periodic_positive_boundary
end
end AttackOnStokes.Bridges.O3PeriodicCrossTest
