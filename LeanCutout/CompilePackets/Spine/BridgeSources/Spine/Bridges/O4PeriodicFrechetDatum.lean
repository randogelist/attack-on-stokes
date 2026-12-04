import Spine.Bridges.O4PeriodicDataTower
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # O4: exact periodic smooth datum topology

The two directions of the datum equivalence use the native physical
uniform jets and the cofinal critical Sobolev Hilbert norms. The
reverse estimate is the Fourier synthesis estimate in DataTower;
the forward estimate is the integer-order Parseval bound below.

This module concerns the DATA space. It does not assert persistence
in the nonlinear all-order trajectory tower, nor a Lie bracket on
the critical Hilbert completion. Source candidate, no compiler receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicFrechetDatum

open MeasureTheory Set Filter FourierTrace
open O4PeriodicHalfLine O4PeriodicPhysicalData O4PeriodicDataTower
open scoped ENNReal InnerProductSpace Topology BigOperators ContDiff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (q : ℕ)

private abbrev primes := DomainFrechetIsomorphism.coordinatePrimes (q+2)

/-- Native integer-order Parseval sum, with the original physical
Haar coefficients. The zero mode contributes exactly zero. -/
private theorem physicalEnergy_sum (v : PhysicalData q) (r : ℕ) :
    HasSum (fun k : O4PeriodicPhysicalData.Freq q =>
      (4*Real.pi^2*D2_TORUS.Primes.squaredRadius k)^r *
        ∑ i, ‖ModifiedNSE.Physical.coeff v.val k i‖^2)
      (D2_TORUS.physicalSobolevEnergy v r) := by
  unfold D2_TORUS.physicalSobolevEnergy
  have H := hasSum_sum (s:=Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (q+2)))) =>
      D2_TORUS.physicalEnergyLevel_hasSum v i r [])
  refine H.congr_fun ?_
  intro k
  simp [D2_TORUS.multiplier,Finset.mul_sum]

/-- Every cofinal native Hilbert datum is bounded by an integer-order
physical Sobolev energy. The critical order itself need not be integer. -/
theorem encodeLevel_energy_bound (v : PhysicalData q) (j : ℕ) :
    ‖encodeLevel q j v‖^2 ≤ D2_TORUS.physicalSobolevEnergy v (q+j) := by
  let M := model q
  let a := encodeLevel q j v
  let g (k : Lattice (q+2)) : Velocity (q+2) :=
    WithLp.toLp 2 (ModifiedNSE.Physical.coeff v.val k.val)
  have he : coefficients M (levelOrder q j) a = g := by
    funext k
    ext i
    have hh := congrFun (congrFun (encodeLevel_coeff q j v) k.val) i
    change coefficients M (levelOrder q j) a k i = g k i
    simpa only [raw_nonzero q (levelOrder q j) a k.val k.property i,
      g,PiLp.toLp_apply] using hh
  let b (k : O4PeriodicPhysicalData.Freq q) :=
    (4*Real.pi^2*D2_TORUS.Primes.squaredRadius k)^(q+j) *
      ∑ i, ‖ModifiedNSE.Physical.coeff v.val k i‖^2
  have hb : Function.support b ⊆ {k : O4PeriodicPhysicalData.Freq q | k ≠ 0} := by
    intro k hk hz
    subst k
    exact hk (by simp [b,(D2_TORUS.physical_constrained v.property).2.1])
  have H := (hasSum_subtype_iff_of_support_subset hb).2 (physicalEnergy_sum q v (q+j))
  change HasSum (fun k : Lattice (q+2) => b k.val)
    (D2_TORUS.physicalSobolevEnergy v (q+j)) at H
  have hs : HasSum (fun k : Lattice (q+2) =>
      M.m k^(q+j)*‖g k‖^2) (D2_TORUS.physicalSobolevEnergy v (q+j)) := by
    simpa only [M,model,CriticalDuhamel.Periodic.model,FourierTrace.periodic,
      if_true,zero_add,latticeEigen,D2_TORUS.Primes.squaredRadius,b,g,
      EuclideanSpace.norm_sq_eq,PiLp.toLp_apply] using H
  have hn (k : Lattice (q+2)) : 0 ≤ M.m k^(q+j)*‖g k‖^2 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (M.one_le k)) _) (sq_nonneg _)
  have hI : Integrable (fun k : Lattice (q+2) =>
      M.m k^(q+j)*‖g k‖^2) Measure.count := by
    apply integrable_count_iff.2
    simpa only [Real.norm_of_nonneg (hn _)] using hs.summable
  have hInt : (∫ k : Lattice (q+2), M.m k^(q+j)*‖g k‖^2 ∂Measure.count) =
      D2_TORUS.physicalSobolevEnergy v (q+j) := by
    rw [integral_countable hI]
    simpa [Measure.real,measureReal_def] using hs.tsum_eq
  change ‖a‖^2 ≤ _
  rw [weighted_norm M (levelOrder q j) a,he]
  change (∫ k : Lattice (q+2), M.m k^(levelOrder q j)*‖g k‖^2 ∂Measure.count) ≤ _
  rw [← hInt]
  apply integral_mono_of_nonneg
  · exact .of_forall fun k => mul_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (M.one_le k)) _) (sq_nonneg _)
  · exact hI
  · apply Filter.Eventually.of_forall
    intro k
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (M.one_le k)
    unfold levelOrder order
    push_cast
    have hq : 0 ≤ (q:ℝ) := by positivity
    linarith

/-- Finite sum of squared uniform physical jets, with exactly the same
derivative indexing as D2's integer-order physical Sobolev energy. -/
def jetSqBudget (v : PhysicalData q) (i : Fin (q+2)) :
    ℕ → List (Fin (q+2)) → ℝ
  | 0,w => ‖D2_TORUS.jetMap v w i‖^2
  | n+1,w => ∑ j : Fin (q+2), jetSqBudget v i n (j::w)

def jetSqTotal (v : PhysicalData q) (n : ℕ) : ℝ :=
  ∑ i : Fin (q+2), jetSqBudget q v i n []

theorem jetSqBudget_nonneg (v : PhysicalData q) (i : Fin (q+2))
    (n : ℕ) (w : List (Fin (q+2))) :
    0 ≤ jetSqBudget q v i n w := by
  induction n generalizing w with
  | zero => exact sq_nonneg _
  | succ n ih =>
    exact Finset.sum_nonneg fun j _ => ih (j::w)

theorem jetSqTotal_nonneg (v : PhysicalData q) (n : ℕ) :
    0 ≤ jetSqTotal q v n :=
  Finset.sum_nonneg fun i _ => jetSqBudget_nonneg q v i n []

/-- The probability normalization is the native product of unit-circle
Haar probability measures, not a rescaling of the physical norm. -/
private theorem haar_probability :
    IsProbabilityMeasure (D2_TORUS.haarVolume (q+2)) := by
  change IsProbabilityMeasure
    (Measure.pi (fun _ : Fin (q+2) => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
  infer_instance

private theorem physicalEnergy_jet_bound (v : PhysicalData q)
    (i : Fin (q+2)) (n : ℕ) (w : List (Fin (q+2))) :
    D2_TORUS.physicalEnergyLevel v i n w ≤ jetSqBudget q v i n w := by
  induction n generalizing w with
  | zero =>
    let μ := D2_TORUS.haarVolume (q+2)
    letI : IsProbabilityMeasure μ := haar_probability q
    change (∫ x, ‖D2_TORUS.jetMap v w i x‖^2 ∂μ) ≤
      ‖D2_TORUS.jetMap v w i‖^2
    calc
      _ ≤ ∫ _ : D2_TORUS.Torus (q+2), ‖D2_TORUS.jetMap v w i‖^2 ∂μ := by
        apply integral_mono_of_nonneg
          (.of_forall fun _ => sq_nonneg _) (integrable_const _)
        exact .of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
          ((D2_TORUS.jetMap v w i).norm_coe_le_norm x) 2
      _ = _ := by simp
  | succ n ih =>
    change (∑ j : Fin (q+2), D2_TORUS.physicalEnergyLevel v i n (j::w)) ≤
      ∑ j : Fin (q+2), jetSqBudget q v i n (j::w)
    exact Finset.sum_le_sum fun j _ => ih (j::w)

theorem encodeLevel_jet_bound (v : PhysicalData q) (j : ℕ) :
    ‖encodeLevel q j v‖^2 ≤ jetSqTotal q v (q+j) := by
  apply (encodeLevel_energy_bound q v j).trans
  unfold D2_TORUS.physicalSobolevEnergy jetSqTotal
  exact Finset.sum_le_sum fun i _ => physicalEnergy_jet_bound q v i (q+j) []

private theorem jetSqBudget_tendsto {ι : Type*} (l : Filter ι)
    (v : ι → PhysicalData q)
    (h : ∀ w i, Tendsto (fun z => ‖D2_TORUS.jetMap (v z) w i‖) l (𝓝 0))
    (i : Fin (q+2)) (n : ℕ) (w : List (Fin (q+2))) :
    Tendsto (fun z => jetSqBudget q (v z) i n w) l (𝓝 0) := by
  induction n generalizing w with
  | zero =>
    simpa only [jetSqBudget,zero_pow (by decide : (2:ℕ) ≠ 0)] using (h w i).pow 2
  | succ n ih =>
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin (q+2)))
      (fun j _ => ih (j::w))
    simpa only [jetSqBudget,Finset.sum_const_zero] using H

theorem encodeTower_sub (v w : PhysicalData q) :
    encodeTower q (v-w) = encodeTower q v-encodeTower q w :=
  (GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q).map_sub v w

/-- The actual physical Fréchet topology controls every cofinal Hilbert
coordinate. This is the direction missing from the preceding datum tower. -/
theorem continuous_encodeTower :
    Continuous[D2_TORUS.physicalTopology (q+2),inferInstance] (encodeTower q) := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  have hi : Topology.IsInducing (fun v : PhysicalData q =>
      fun w i => D2_TORUS.jetMap v w i) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro v
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hid := hi.tendsto_nhds_iff.mp
    ((tendsto_id : Tendsto id (𝓝 v) (𝓝 v)))
  have jets (w : List (Fin (q+2))) (i : Fin (q+2)) :
      Tendsto (fun a : PhysicalData q => ‖D2_TORUS.jetMap (a-v) w i‖)
        (𝓝 v) (𝓝 0) := by
    simp only [D2_TORUS.jetMap_sub (primes q)]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hid w) i)
  have H := tendsto_finsetSum (Finset.univ : Finset (Fin (q+2)))
    (fun i _ => jetSqBudget_tendsto q (𝓝 v) (fun a : PhysicalData q => a-v)
      jets i (q+j) [])
  have hB : Tendsto (fun a : PhysicalData q => jetSqTotal q (a-v) (q+j))
      (𝓝 v) (𝓝 0) := by
    simpa only [jetSqTotal,Finset.sum_const_zero] using H
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hB
  apply squeeze_zero (fun a => norm_nonneg _)
  · intro a
    change ‖encodeLevel q j a-encodeLevel q j v‖ ≤
      Real.sqrt (jetSqTotal q (a-v) (q+j))
    have e := congrArg (fun z : DataTower q => z.val j) (encodeTower_sub q a v)
    change encodeLevel q j (a-v) = encodeLevel q j a-encodeLevel q j v at e
    rw [← e]
    exact (Real.le_sqrt (norm_nonneg _) (jetSqTotal_nonneg q _ _)).2
      (encodeLevel_jet_bound q (a-v) j)
  · simpa only [Function.comp_def,Real.sqrt_zero] using hs

/-- The native physical uniform-jet topology is exactly the coherent
cofinal Hilbert topology. Neither the weaker critical subspace topology
nor a new arbitrary topology on physical fields is used. -/
def GGH_PERIODIC_COFINAL_DATUM_FRECHET_EQUIV :
    letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
    PhysicalData q ≃L[ℝ] DataTower q := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  exact {
    GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q with
    continuous_toFun := continuous_encodeTower q
    continuous_invFun := continuous_decodeTower q }

/-- The original physical critical trace inclusion is now continuous
with respect to its original smooth topology. -/
theorem continuous_encode :
    Continuous[D2_TORUS.physicalTopology (q+2),inferInstance] (encode q) := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  have h := (FrechetTower.ev (down q) 0).continuous.comp (continuous_encodeTower q)
  apply h.congr
  intro a
  exact encodeLevel_zero q a

/-- Pull the native critical admission domain back to the original
physical data space. This is an open domain, not the whole data space. -/
def physicalAdmitted {ν : ℝ} (hν : 0 < ν) : Set (PhysicalData q) :=
  encode q ⁻¹' O4PeriodicAtlas.admitted q hν

theorem physicalAdmitted_open {ν : ℝ} (hν : 0 < ν) :
    IsOpen[D2_TORUS.physicalTopology (q+2)] (physicalAdmitted q hν) := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  exact (O4PeriodicAtlas.open_admitted q hν).preimage (continuous_encode q)

/-- Continuity of the physical solution chart into the original critical
half-line Hilbert graph. The stronger Fréchet trajectory chart is not
claimed here. -/
theorem physicalChart_continuous {ν : ℝ} (hν : 0 < ν) :
    letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
    ContinuousOn (fun a : PhysicalData q => O4PeriodicAtlas.chart q hν (encode q a))
      (physicalAdmitted q hν) := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  exact (O4PeriodicAtlas.chart_continuous q hν).comp
    (continuous_encode q).continuousOn (fun _ ha => ha)

/-- Continuous real-linear inclusion of the exact physical smooth
datum into its original critical Fourier Hilbert space. -/
def encodeCLM :
    letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
    PhysicalData q →L[ℝ] V q := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  exact (FrechetTower.ev (down q) 0).comp
    (GGH_PERIODIC_COFINAL_DATUM_FRECHET_EQUIV q).toContinuousLinearMap

theorem encodeCLM_apply (a : PhysicalData q) :
    letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
    encodeCLM q a = encode q a :=
  encodeLevel_zero q a

theorem encode_line (a h : PhysicalData q) (t : ℝ) :
    encode q (a+t • h) = encode q a+t • encode q h := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  have e := (encodeCLM q).map_add a (t • h)
  simpa only [map_smul,encodeCLM_apply] using e

/-- The selected critical trajectory has exactly the original physical
datum as trace, whenever that datum is admitted. -/
theorem physicalChart_trace {ν : ℝ} (hν : 0 < ν)
    (a : PhysicalData q) (ha : a ∈ physicalAdmitted q hν) :
    O4PeriodicGraph.trace q (O4PeriodicAtlas.chart q hν (encode q a)) =
      encode q a :=
  O4PeriodicAtlas.chart_trace q hν ha

/-- The actual directional derivative for a smooth physical perturbation,
with limit in the original critical trajectory graph norm.
This is not yet a derivative limit in all higher graph norms. -/
theorem physicalChart_critical_derivative {ν : ℝ} (hν : 0 < ν)
    (a : PhysicalData q) (ha : a ∈ physicalAdmitted q hν) (h : PhysicalData q) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (O4PeriodicAtlas.chart q hν (encode q (a+t • h)) -
        O4PeriodicAtlas.chart q hν (encode q a))) (𝓝[≠] 0)
      (𝓝 (O4PeriodicAtlas.tangent q hν (encode q a) (encode q h))) := by
  have H := ((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
    (encode q a) ha).2.1
  simpa only [encode_line] using
    (H.hasLineDerivAt (encode q h)).tendsto_slope_zero

theorem physicalTangent_trace {ν : ℝ} (hν : 0 < ν)
    (a : PhysicalData q) (ha : a ∈ physicalAdmitted q hν) (h : PhysicalData q) :
    O4PeriodicGraph.trace q
      (O4PeriodicAtlas.tangent q hν (encode q a) (encode q h)) = encode q h :=
  ((O4PeriodicAtlas.GGH_PERIODIC_HALF_LINE_LOCAL_ATLAS q hν).2
    (encode q a) ha).2.2.2 (encode q h)

#check @encodeLevel_energy_bound
#check @encodeLevel_jet_bound
#check @GGH_PERIODIC_COFINAL_DATUM_FRECHET_EQUIV
#check @physicalAdmitted_open
#check @physicalChart_continuous
#check @physicalChart_critical_derivative
#check @physicalTangent_trace

end
end AttackOnStokes.Bridges.O4PeriodicFrechetDatum
