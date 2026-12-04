import Spine.Bridges.O6BandActionTransfer
import Spine.Bridges.O2PeriodicKineticCalibration
import Spine.Bridges.D2_TORUS
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# O6: literal periodic Galerkin cutoff and physical action calibration

The existing ModifiedNSE.PeriodicGalerkinTower uses integer Euclidean
radii N, whereas StokesSpectrum.P uses integer bounds on the angular
Sobolev symbol. The ceiling reindexing below preserves the exact
finite set of retained lattice modes, including boundary frequencies.

The cutoff field is synthesized from the actual tower coefficients
and embedded into the original Haar L² space. Its MMSM midpoint
charge is the actual finite Fourier sum. Thus the probability
observable can be taken from this tower without changing its law,
normalization or cutoff index.

This module does not identify the time-dependent projected equation
with the native critical graph, prove probability tightness, or
assert compiler/certification evidence.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace AttackOnStokes.Bridges.O6PeriodicCutoffCalibration
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology BigOperators InnerProductSpace
open WeakQFDimensional DimensionalGGHMMSM
open O6ProjectedResponse O6BandActionTransfer
noncomputable section

section Index

/-- The box enumeration in unitModes loses no mode in the radius-N ball. -/
theorem mem_unitModes_iff {d N : ℕ} (k : ModifiedNSE.Mode d) :
    k ∈ ModifiedNSE.unitModes d N ↔
      k ≠ 0 ∧ ModifiedNSE.latticeSq k ≤ (N : ℤ)^2 := by
  classical
  unfold ModifiedNSE.unitModes
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h.2
  · rintro ⟨hk, hsq⟩
    have coordSq (i : Fin d) : (k i)^2 ≤ (N : ℤ)^2 :=
      (Finset.single_le_sum (s:=Finset.univ)
        (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)).trans hsq
    have bounds (i : Fin d) : -(N : ℤ) ≤ k i ∧ k i ≤ N := by
      apply abs_le.mp
      by_contra! h
      have hp : 0 < (|k i|-(N : ℤ))*(|k i|+(N : ℤ)) := by
        apply mul_pos (sub_pos.mpr h)
        have hN : 0 ≤ (N : ℤ) := by positivity
        linarith
      nlinarith only [hp, sq_abs (k i), coordSq i]
    let q (i : Fin d) : Fin (2*N+1) :=
      ⟨(k i+(N:ℤ)).toNat, by
        have h := bounds i
        omega⟩
    refine ⟨⟨q,?_⟩,hk,hsq⟩
    funext i
    change ((k i+(N:ℤ)).toNat : ℤ)-(N:ℤ) = k i
    have h := bounds i
    omega

def bandRadius (hom : Bool) (N : ℕ) : ℝ :=
  (if hom then 0 else 1) + 4*Real.pi^2*(N:ℝ)^2

def bandIndex (hom : Bool) (N : ℕ) : ℕ := ⌈bandRadius hom N⌉₊

theorem bandRadius_nonneg (hom : Bool) (N : ℕ) : 0 ≤ bandRadius hom N := by
  cases hom <;> unfold bandRadius <;> simp <;> positivity

theorem symbol_eq_latticeSq (d : ℕ) (hom : Bool) (k : FourierTrace.Lattice d) :
    (FourierTrace.periodic d hom).m k =
      (if hom then 0 else 1) + 4*Real.pi^2*(ModifiedNSE.latticeSq k.val : ℝ) := by
  change (if hom then 0 else 1) + FourierTrace.latticeEigen k = _
  unfold FourierTrace.latticeEigen ModifiedNSE.latticeSq
  push_cast <;> rfl

/-- Ceiling rather than floor is needed to retain the boundary shell.
The next possible squared lattice radius is separated by at least 4π². -/
theorem bandIndex_exact (d : ℕ) (hom : Bool) (N : ℕ)
    (k : FourierTrace.Lattice d) :
    (FourierTrace.periodic d hom).m k ≤ (bandIndex hom N : ℝ) ↔
      k.val ∈ ModifiedNSE.unitModes d N := by
  rw [mem_unitModes_iff, and_iff_right k.property, symbol_eq_latticeSq]
  constructor
  · intro h
    by_contra! hn
    have hi : (N:ℤ)^2+1 ≤ ModifiedNSE.latticeSq k.val := by omega
    have hr : (N:ℝ)^2+1 ≤ (ModifiedNSE.latticeSq k.val:ℝ) := by
      exact_mod_cast hi
    have hπ : 1 < 4*Real.pi^2 := by
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
    have hg := mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 4*Real.pi^2 by positivity)
    have hc := Nat.ceil_lt_add_one (bandRadius_nonneg hom N)
    change (bandIndex hom N:ℝ) < bandRadius hom N+1 at hc
    unfold bandRadius at hc
    linarith only [h,hg,hc,hπ]
  · intro h
    have hr : (ModifiedNSE.latticeSq k.val:ℝ) ≤ (N:ℝ)^2 := by
      exact_mod_cast h
    apply le_trans _ (Nat.le_ceil (bandRadius hom N))
    unfold bandRadius
    exact add_le_add_left (mul_le_mul_of_nonneg_left hr (by positivity)) _

theorem bandIndex_ge (hom : Bool) (N : ℕ) : N ≤ bandIndex hom N := by
  have hN : (N:ℝ) ≤ (N:ℝ)^2 := by
    cases N with
    | zero => norm_num
    | succ n =>
      have h : (1:ℝ) ≤ (n.succ:ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ (n.succ:ℝ) by positivity)]
  have hπ : 1 ≤ 4*Real.pi^2 := by
    nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hb : (N:ℝ) ≤ bandRadius hom N := by
    have hh := mul_le_mul_of_nonneg_right hπ (sq_nonneg (N:ℝ))
    have hz : (0:ℝ) ≤ (if hom then 0 else 1) := by cases hom <;> simp
    unfold bandRadius
    linarith
  exact_mod_cast hb.trans (Nat.le_ceil (bandRadius hom N))

theorem bandIndex_tendsto (hom : Bool) :
    Tendsto (bandIndex hom) atTop atTop :=
  tendsto_atTop_atTop.mpr (fun n => ⟨n,fun j hj => hj.trans (bandIndex_ge hom j)⟩)

theorem reindexed_cut_strong (d : ℕ) (hom : Bool)
    (a : H (FourierTrace.periodic d hom)) :
    Tendsto (fun N => StokesSpectrum.P (FourierTrace.periodic d hom)
      (bandIndex hom N) a) atTop (𝓝 a) :=
  ((FourierTrace.scale (FourierTrace.periodic d hom)).strong a).comp
    (bandIndex_tendsto hom)

end Index

section ReindexedGraph
open GraphData
open AttackOnStokes
variable (d : ℕ) (hom : Bool)
variable {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}
local notation "G" => FourierTrace.periodic d hom
variable (emb : Bounded G (!hom) hT hν c) (hc : 0 ≤ c)

/-- Convergence along the exact original radius-N family, without
identifying it with the probability law of some other subsequence.
The remaining input is the time-dependent equation calibration of
the original tower with these projected graph hits. -/
theorem reindexed_band_actions_tendsto
    (B : H G →L[ℝ] H G →L[ℝ] H G) (sym : ∀ x y, B x y = B y x)
    (a : H G) (x : Data G T) (u : ℕ → Data G T) (r : ℕ)
    (hx : criticalDuhamelGraph (quadratic G emb hc B) x =
      (ResponseCoordinates.coordinates G hν).symm (a,0))
    (hit : ∀ N, criticalDuhamelGraph
      (quadratic G emb hc (projectB (StokesSpectrum.P G (bandIndex hom N)) B))
        (u N) =
      (ResponseCoordinates.coordinates G hν).symm
        (StokesSpectrum.P G (bandIndex hom N) a,0)) :
    Tendsto (fun N => slabAction G emb hc r (u N)) atTop
      (𝓝 (slabAction G emb hc r x)) := by
  apply (slabAction_continuous G emb hc r).continuousAt.tendsto.comp
  exact native_projected_hits_of_strong G emb hc B sym
    (fun N => StokesSpectrum.P G (bandIndex hom N))
    (fun N => band_norm G (bandIndex hom N))
    (reindexed_cut_strong d hom) a x u hx hit

end ReindexedGraph

section Physical

open D3_QFB.EnergyPath
open O2PeriodicSignedWork O2PeriodicKineticCalibration

-- The same probability Haar convention as ModifiedNSE.Physical.coeff.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev phys (d : ℕ) := D3_QFB.EnergyPath.periodic d
private instance torusFinite (d : ℕ) : IsFiniteMeasure (phys d).μ := by
  change IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d)))
  infer_instance

/-- A supplied physical L² representative has exactly the original
scalar coefficients, with no change of frequency convention. -/
theorem coefficient_of_rep {d : ℕ}
    (a : D3_QFB.EnergyPath.Field (phys d)) (u : ModifiedNSE.Physical.Field d)
    (same : (fun x => a x) =ᵐ[(phys d).μ] u) (k : ModifiedNSE.Mode d) (i : Fin d) :
    (torusFourier d a k) i = ModifiedNSE.Physical.coeff u k i := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ : Fin d => ℂ) i
  change L (∫ x, UnitAddTorus.mFourier (-k) x • complexify d (a x)
    ∂(phys d).μ) = _
  rw [← L.integral_comp_comm (fourier_integrable d a k)]
  unfold ModifiedNSE.Physical.coeff UnitAddTorus.mFourierCoeff
  change (∫ x, L (UnitAddTorus.mFourier (-k) x • complexify d (a x))
    ∂(phys d).μ) =
      ∫ x, UnitAddTorus.mFourier (-k) x • ((u x i:ℝ):ℂ) ∂(phys d).μ
  apply integral_congr_ae
  filter_upwards [same] with x hx
  rw [map_smul]
  change UnitAddTorus.mFourier (-k) x • (complexify d (a x)) i = _
  rw [complexify_coordinate,hx]

/-- Every actual finite-tower slice satisfies the registered rapid,
mean-zero, real and solenoidal coefficient constraints. -/
theorem tower_constraint {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    D2_TORUS.Primes.Constraint (g.coeff N t) := by
  classical
  refine ⟨?_,?_,g.reality N t ht,g.solenoidal N t ht⟩
  · intro m i
    apply summable_of_ne_finset_zero (s:=ModifiedNSE.unitModes d N)
    intro k hk
    simp [g.support N t ht k hk i]
  · intro i
    apply g.support N t ht 0 _ i
    intro h
    exact ((mem_unitModes_iff (d:=d) (N:=N) 0).mp h).1 rfl

def towerSliceMap {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    C(UnitAddTorus (Fin d),Vec d) :=
  ⟨ModifiedNSE.PhysicalFourierSynthesis.field (g.coeff N t),
    ModifiedNSE.InitialEnergy.continuous_of_admissible
      (D2_TORUS.reconstructed_admissible (tower_constraint g N ht))⟩

/-- The actual Galerkin coefficients determine a physical L² field on
the registered torus. Negative times are irrelevant to every budget. -/
def towerField {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) (t : ℝ) :
    D3_QFB.EnergyPath.Field (phys d) :=
  if ht : 0 ≤ t then (towerSliceMap g N t ht).toLp 2 (phys d).μ ℝ else 0

theorem towerField_coeff {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (k : ModifiedNSE.Mode d) (i : Fin d) :
    (torusFourier d (towerField g N t) k) i = g.coeff N t k i := by
  have h : (fun x => towerField g N t x) =ᵐ[(phys d).μ]
      ModifiedNSE.PhysicalFourierSynthesis.field (g.coeff N t) := by
    rw [towerField,dif_pos ht]
    exact ContinuousMap.coeFn_toLp (phys d).μ (towerSliceMap g N t ht)
  rw [coefficient_of_rep _ _ h]
  exact congrArg (fun c : ModifiedNSE.Coeff d => c k i)
    (D2_TORUS.reconstructed_coeff (tower_constraint g N ht))

theorem radius_eq_weight (d : ℕ) (k : ModifiedNSE.Mode d) :
    waveRadius d k^(d-1) = ModifiedNSE.frequencyWeight k := by
  have hsq : ‖latticeVector d k‖^2 = (ModifiedNSE.latticeSq k:ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold ModifiedNSE.latticeSq latticeVector
    push_cast <;> rfl
  have hn : ‖latticeVector d k‖ = Real.sqrt (ModifiedNSE.latticeSq k:ℝ) := by
    rw [← hsq,Real.sqrt_sq (norm_nonneg _)]
  rw [waveRadius,ModifiedNSE.frequencyWeight,hn]

/-- Literal equality of the MMSM physical midpoint charge and the
registered finite Galerkin charge, at every nonnegative time. -/
theorem towerField_charge {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    torusSq d (d-1) (towerField g N t) =
      ENNReal.ofReal (ModifiedNSE.spectralSquare
        (ModifiedNSE.unitModes d N) (g.coeff N t)) := by
  classical
  let S := ModifiedNSE.unitModes d N
  let u := towerField g N t
  rw [torusSq_modes]
  have hz (k : ModifiedNSE.Mode d) (hk : k ∉ S) :
      ENNReal.ofReal (modeSq d (d-1) u k) = 0 := by
    have he : torusFourier d u k = 0 := by
      apply PiLp.ext
      intro i
      change (torusFourier d (towerField g N t) k) i = _
      rw [towerField_coeff g N ht k i,g.support N t ht k hk i] <;> simp
    simp [modeSq,he]
  rw [tsum_eq_sum (s:=S) hz,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d (d-1) u k)]
  apply congrArg ENNReal.ofReal
  unfold ModifiedNSE.spectralSquare
  apply Finset.sum_congr rfl
  intro k hk
  have hn := ((mem_unitModes_iff (d:=d) (N:=N) k).mp hk).1
  simp only [modeSq,hn,if_false,radius_eq_weight,
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ * ‖(torusFourier d (towerField g N t) k) i‖^2 = _
  rw [towerField_coeff g N ht k i,Complex.normSq_eq_norm_sq]

/-- Normalized original tower budget, using the same index N as the
existing tower and exactly the MMSM viscosity scaling. -/
def normalizedTowerBudget {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (H : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 H, (ENNReal.ofReal (ModifiedNSE.spectralSquare
    (ModifiedNSE.unitModes d N) (g.coeff N t)))^2 / ENNReal.ofReal (ν^3)

theorem tower_action_eq {d : ℕ} {ν : ℝ} {a : ModifiedNSE.Coeff d}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (H : ℝ) (N : ℕ) :
    action (phys d) (torusSq d (d-1)) ν (towerField g N) (Icc 0 H) =
      normalizedTowerBudget g H N := by
  unfold action normalizedTowerBudget
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [towerField_charge g N ht.1]

end Physical

#check @reindexed_band_actions_tendsto
#check @bandIndex_exact
#check @reindexed_cut_strong
#check @towerField_coeff
#check @towerField_charge
#check @tower_action_eq

end
end AttackOnStokes.Bridges.O6PeriodicCutoffCalibration
