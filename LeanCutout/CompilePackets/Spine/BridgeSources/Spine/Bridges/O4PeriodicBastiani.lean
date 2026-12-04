import Spine.Bridges.O4FiniteLossAtlas
import Spine.Bridges.CriticalDampedPhase
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # O4: Bastiani smoothness of the actual periodic half-line solution atlas

For output order j>0, take input order 2j+1. The damped phase curve
is C^(2j) in operator norm. A fixed finite translation jet of the
critical solution chart is smooth in that input datum, by the finite
parameter-jet theorem. Bounded deterministic radial reconstruction
recovers the exact higher normalized forcing coordinate. The trace
is lowered from the same input level by the native Sobolev multiplier.

Consequently the finite-loss atlas theorem applies to the actual
coherent periodic trajectory tower, on its admitted open domain.
No claim of universal admission, physical weak-path lifting, or
Euclidean calibration is made. Source candidate only.
-/

namespace AttackOnStokes.Bridges.O4PeriodicBastiani

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicGlobalOrbit
open O4PeriodicTrajectoryTower O4FiniteLossAtlas
open scoped ENNReal Interval Topology ContDiff InnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)

private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))

/-- The bounded continuous scalar symbol is included in its actual
L-infinity Fourier multiplier space. -/
private def bcfLp {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) : (G →ᵇ ℂ) →L[ℝ] Lp ℂ ∞ μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f.memLp_top (μ:=μ)).toLp f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
        intro f
        rw [one_mul]
        change ‖(f.memLp_top (μ:=μ)).toLp f‖ ≤ ‖f‖
        rw [Lp.norm_toLp,eLpNorm_exponent_top]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (eLpNormEssSup_le_of_ae_bound
            (.of_forall fun ξ => f.norm_coe_le_norm ξ))).trans_eq
              (ENNReal.toReal_ofReal (norm_nonneg _)))

private def symbolOperator :
    (Lattice (q+2) →ᵇ ℂ) →L[ℝ] V q →L[ℝ] V q :=
  let M := model q
  let B := (ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity (q+2))).holderL M.μ ∞ 2 2
  let C := B.bilinearComp (bcfLp M.μ) (solenoidal M).subtypeL
  (ContinuousLinearMap.compL ℝ (V q) (Field M) (V q)
    (solenoidal M).orthogonalProjectionOnto).comp C

private theorem dir_bound (i : Fin (q+2)) (k : Lattice (q+2)) :
    |(Dir q i).q k| ≤ rho q k :=
  ((Dir q i).bound k).trans ((CriticalMetric.physical (model q) false).bound k)

private def dampedSymbol (i : Fin (q+2)) (N : ℕ) (h : ℝ) :
    Lattice (q+2) →ᵇ ℂ :=
  CriticalDampedPhase.jet (rho q) (Dir q i).q
    (continuous_of_discreteTopology : Continuous (rho q))
    (continuous_of_discreteTopology : Continuous (Dir q i).q)
    (rho_one q) (dir_bound q i) N 0 (Nat.zero_le _) h

/-- A single finite loss gives an operator-valued differentiable phase
curve. The operator is defined even away from the compatible smooth
datum tower; only its calibrated restriction is used for the chart. -/
def dampedPhase (i : Fin (q+2)) (N : ℕ) (h : ℝ) : V q →L[ℝ] V q :=
  symbolOperator q (dampedSymbol q i N h)

theorem dampedPhase_smooth (i : Fin (q+2)) {N m : ℕ} (hm : m+1 ≤ N) :
    ContDiff ℝ m (dampedPhase q i N) := by
  apply (symbolOperator q).contDiff.comp
  unfold dampedSymbol
  apply CriticalDampedPhase.regularity
  omega

/-- At every coherent datum the damped phase is precisely the original
undamped translation of the critical datum, with no change of trace. -/
theorem dampedPhase_calibrated (a : DataTower q) (i : Fin (q+2))
    (N : ℕ) (h : ℝ) :
    dampedPhase q i N h (a.val N) = space q i h (a.val 0) := by
  let M := model q
  let f := dampedSymbol q i N h
  let B := (ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity (q+2))).holderL M.μ ∞ 2 2
  let v := B (bcfLp M.μ f) (a.val N).val
  have he : v = (space q i h (a.val 0)).val := by
    apply Lp.ext
    have H := (ContinuousLinearMap.lsmul ℝ ℂ (E:=Velocity (q+2))).coeFn_holder
      (r:=2) (bcfLp M.μ f) (a.val N).val
    have Hf : ⇑(bcfLp M.μ f) =ᵐ[M.μ] f := (f.memLp_top (μ:=M.μ)).coeFn_toLp
    filter_upwards [H,Hf,
      GraphPhaseRegularity.translate_ae M (Dir q i).q (Dir q i).meas
        (Dir q i).odd (a.val 0) h] with k hk hf hs
    change v k = (bcfLp M.μ f) k • (a.val N).val k at hk
    change (space q i h (a.val 0)).val k =
      Complex.exp ((h:ℂ)*(((Dir q i).q k:ℂ)*Complex.I)) • (a.val 0).val k at hs
    rw [hk,hf,hs]
    have hsymbol := CriticalDampedPhase.jet_zero (rho q) (Dir q i).q
      (continuous_of_discreteTopology : Continuous (rho q))
      (continuous_of_discreteTopology : Continuous (Dir q i).q)
      (rho_one q) (dir_bound q i) N h k
    change f k = _ at hsymbol
    rw [hsymbol,tower_point q a N k]
    simp only [rho,inv_pow,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
    congr 1 <;> (rw [mul_comm Complex.I] <;> ring)
  change (solenoidal M).orthogonalProjectionOnto v = space q i h (a.val 0)
  rw [he]
  exact (solenoidal M).orthogonalProjectionOnto_mem_subspace_eq_self _

/-- The selected critical chart is equivariant, since the translated
hit has the translated trace and the global graph is injective. -/
theorem chart_covariant {ν : ℝ} (hν : 0 < ν)
    (a : V q) (ha : a ∈ O4PeriodicAtlas.admitted q hν)
    (i : Fin (q+2)) (h : ℝ) :
    O4PeriodicAtlas.chart q hν (space q i h a) =
      phase q i h (O4PeriodicAtlas.chart q hν a) := by
  let u := O4PeriodicAtlas.chart q hν a
  let Q := O4PeriodicGraph.product q hν
  have e : criticalDuhamelGraph Q (phase q i h u) =
      O4PeriodicGraph.heat q (space q i h a) := by
    calc
      _ = phase q i h (criticalDuhamelGraph Q u) := by
        change phase q i h u-Q (phase q i h u) (phase q i h u) =
          phase q i h (u-Q u u)
        rw [← product_covariant q hν i h,map_sub]
      _ = _ := by
        rw [show criticalDuhamelGraph Q u = O4PeriodicGraph.heat q a from
          O4PeriodicAtlas.chart_hit q hν ha,heat_covariant]
  have hb : space q i h a ∈ O4PeriodicAtlas.admitted q hν :=
    (O4PeriodicAtlas.admitted_iff q hν _).mpr ⟨_,e⟩
  exact O4PeriodicGraph.graph_injective q hν
    ((O4PeriodicAtlas.chart_hit q hν hb).trans e.symm)

def loss : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*(n+1)+1

def lowerPower : ℕ → V q →L[ℝ] V q
  | 0 => ContinuousLinearMap.id ℝ (V q)
  | n+1 => (lowerPower n).comp (J (model q))

theorem lowerPower_tower (a : DataTower q) (j n : ℕ) :
    lowerPower q n (a.val (j+n)) = a.val j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change lowerPower q n (J (model q) (a.val (j+(n+1)))) = _
    rw [show j+(n+1) = j+n+1 by omega]
    have he : J (model q) (a.val (j+n+1)) = a.val (j+n) := a.property (j+n)
    rw [he]
    exact ih

/-- Each directional force moment is recovered from a fixed finite
translation jet of the critical solution map. It is an actual function
of the higher datum, not a choice of a Bochner representative. -/
def forceJet {ν : ℝ} (hν : 0 < ν) (n : ℕ) (i : Fin (q+2)) (b : V q) :
    ForceField q :=
  iteratedDeriv (2*(n+1)) (fun h => readForce q
    (O4PeriodicAtlas.chart q hν (dampedPhase q i (loss (n+1)) h b))) 0

theorem forceJet_smooth {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (n : ℕ) (i : Fin (q+2)) :
    ContDiffAt ℝ ∞ (forceJet q hν n i) (a.val (loss (n+1))) := by
  let P := dampedPhase q i (loss (n+1))
  let U := fun b => readForce q (O4PeriodicAtlas.chart q hν b)
  have hP : ContDiffAt ℝ (2*(n+1):ℕ) P 0 :=
    (dampedPhase_smooth q i (N:=loss (n+1)) (m:=2*(n+1)) (by simp [loss])).contDiffAt
  have he : P 0 (a.val (loss (n+1))) = a.val 0 :=
    (dampedPhase_calibrated q a i _ 0).trans (space_zero q i _)
  have hU : ContDiffAt ℝ ∞ U (P 0 (a.val (loss (n+1)))) := by
    rw [he]
    exact (readForce q).contDiff.contDiffAt.comp _
      ((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
        (a.val 0) ha).1
  exact parameterJet_smooth P U (2*(n+1)) _ hP hU

theorem forceJet_exact {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (n : ℕ) (i : Fin (q+2)) :
    ∀ᵐ t ∂halfMeasure, ⇑(forceJet q hν n i (a.val (loss (n+1))) t) =ᵐ[(model q).μ]
      fun k => (frequency q i k)^(2*(n+1)) •
        ((O4PeriodicAtlas.chart q hν (a.val 0)).snd t).val k := by
  let u := O4PeriodicAtlas.chart q hν (a.val 0)
  have he : (fun h => readForce q (O4PeriodicAtlas.chart q hν
      (dampedPhase q i (loss (n+1)) h (a.val (loss (n+1)))))) =
      fun h => readForce q (phase q i h u) := by
    funext h
    rw [dampedPhase_calibrated,chart_covariant q hν _ ha]
  unfold forceJet
  rw [he]
  exact nested_moment_derivative q u i (2*(n+1))
    ((readForce q).contDiff.contDiffAt.comp 0 (chart_orbit q hν a ha i _))

/-- A concrete level map of the coherent graph, smooth in the single
higher datum norm indexed by loss j. The trace coordinate is lowered
from that same higher datum. The radial force coordinate is the
bounded combination of the finite directional jets. -/
def levelMap {ν : ℝ} (hν : 0 < ν) : ℕ → V q → Coordinate q
  | 0 => O4PeriodicAtlas.chart q hν
  | n+1 => fun b =>
      (O4PeriodicAtlas.coordinates q).symm
        (lowerPower q (n+2) b,radialCombine q n (fun i => forceJet q hν n i b))

theorem levelMap_smooth {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (j : ℕ) :
    ContDiffAt ℝ ∞ (levelMap q hν j) (a.val (loss j)) := by
  cases j with
  | zero =>
    exact ((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
      (a.val 0) ha).1
  | succ n =>
    change ContDiffAt ℝ ∞ (fun b => (O4PeriodicAtlas.coordinates q).symm
      (lowerPower q (n+2) b,radialCombine q n (fun i => forceJet q hν n i b))) _
    apply (O4PeriodicAtlas.coordinates q).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
    apply (lowerPower q (n+2)).contDiff.contDiffAt.prodMk
    exact (radialCombine_smooth q n).contDiffAt.comp _
      (contDiffAt_pi.mpr fun i => forceJet_smooth q hν a ha n i)

theorem levelMap_calibrated {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (ha : a ∈ domain q hν) (j : ℕ) :
    (solutionTower q hν a).val j = levelMap q hν j (a.val (loss j)) := by
  rw [solutionTower,dif_pos ha]
  cases j with
  | zero => exact chartTower_base q hν a ha
  | succ n =>
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change ((chartTower q hν a ha).val (n+1)).fst =
        lowerPower q (n+2) (a.val (loss (n+1)))
      rw [chartTower_trace]
      have h := lowerPower_tower q a (n+1) (n+2)
      simpa only [loss,show 2*(n+1)+1 = n+1+(n+2) by omega] using h.symm
    · let u := O4PeriodicAtlas.chart q hν (a.val 0)
      let z := fun i => forceJet q hν n i (a.val (loss (n+1)))
      change ((chartTower q hν a ha).val (n+1)).snd = radialCombine q n z
      apply Lp.ext
      filter_upwards [chartTower_force q hν a ha (n+1),
        radialCombine_ae q u n z (fun i => forceJet_exact q hν a ha n i)]
        with t h₁ h₂
      apply Subtype.ext
      apply Lp.ext
      exact .of_forall fun k => (h₁ k).trans (h₂ k).symm

/-- The selected periodic global solution chart is Bastiani smooth in
the original coherent all-order graph topology. Every admitted section
has its exact two-sided continuous trace readout. -/
theorem GGH_PERIODIC_GLOBAL_BASTIANI_ATLAS {ν : ℝ} (hν : 0 < ν) :
    FrechetTower.BastianiOn (solutionTower q hν) (domain q hν) ∧
      ∀ s : Set (DataTower q), s ⊆ domain q hν →
        Nonempty (s ≃ₜ (solutionTower q hν '' s)) :=
  GGH_PERIODIC_BASTIANI_OF_FINITE_LOSS q hν loss (levelMap q hν)
    (levelMap_calibrated q hν) (levelMap_smooth q hν)

#check @dampedPhase_calibrated
#check @forceJet_exact
#check @levelMap_calibrated
#check @GGH_PERIODIC_GLOBAL_BASTIANI_ATLAS

end
end AttackOnStokes.Bridges.O4PeriodicBastiani
