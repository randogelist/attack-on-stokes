import Spine.Bridges.O6PeriodicCutoffCalibration
import Spine.Bridges.CriticalPeriodic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# O6: literal modal equation of the registered periodic tower

Compare the existing ModifiedNSE finite advective convolution with
the conservative tensor divergence used by SpatialFlux.Periodic.
Solenoidality of each incoming coefficient makes the two contractions
identical. The angular Leray projection is exactly the integer-mode
projection at every nonzero frequency.

The resulting modal derivative uses the same Galerkin coefficients,
viscosity, finite band and native convection. It is not a new
trajectory. The lift of the finite coefficient curves into the
time-dependent Hilbert graph and their physical readout still need
assembly. No probability tightness or compiler evidence is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace AttackOnStokes.Bridges.O6PeriodicModalEquation

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open O6PeriodicCutoffCalibration
noncomputable section

section Algebra
variable {d : ℕ}

def vec (c : ModifiedNSE.Coeff d) (k : ModifiedNSE.Mode d) : Velocity d :=
  WithLp.toLp 2 (c k)

def angular (k : ModifiedNSE.Mode d) : Velocity d :=
  FluxEnergy.wave (fun i => (k i : ℝ))

theorem angular_inner (k : ModifiedNSE.Mode d) (v : Velocity d) :
    ⟪angular k,v⟫_ℂ =
      ((2*Real.pi:ℝ):ℂ) * ∑ i : Fin d, (k i:ℂ)*v i := by
  simp [angular,PiLp.inner_apply,RCLike.inner_apply,FluxEnergy.wave,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc,map_ofNat]

theorem angular_normSq (k : ModifiedNSE.Mode d) :
    ‖angular k‖^2 = 4*Real.pi^2*(ModifiedNSE.latticeSq k:ℝ) := by
  rw [angular,FluxEnergy.square_wave]
  unfold ModifiedNSE.latticeSq
  push_cast <;> rfl

theorem latticeSq_ne_zero {k : ModifiedNSE.Mode d} (hk : k ≠ 0) :
    (ModifiedNSE.latticeSq k : ℂ) ≠ 0 := by
  have hex : ∃ i : Fin d, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i,hi⟩ := hex
  have hp : 0 < (k i)^2 := sq_pos_of_ne_zero hi
  have hs : (k i)^2 ≤ ModifiedNSE.latticeSq k :=
    Finset.single_le_sum (s:=Finset.univ)
      (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  exact_mod_cast (hp.trans_le hs).ne'

/-- The factor 2π in the angular vector cancels in the Leray map. -/
theorem project_eq_leray (k : ModifiedNSE.Mode d) (hk : k ≠ 0)
    (v : Velocity d) (i : Fin d) :
    (ProjectedTensor.project (angular k) v) i =
      ModifiedNSE.lerayMode k (fun j => v j) i := by
  rw [ProjectedTensor.project_formula,angular_inner,angular_normSq]
  simp only [ModifiedNSE.lerayMode,hk,if_false,PiLp.sub_apply,PiLp.smul_apply,
    angular,FluxEnergy.wave,PiLp.toLp_apply,smul_eq_mul]
  have hK := latticeSq_ne_zero hk
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hK,hπ] <;> ring

/-- At each incoming mode, p·c(p)=0 changes the advective
(k-p) contraction into the conservative k contraction. -/
theorem advective_eq_conservative
    (c : ModifiedNSE.Coeff d)
    (divfree : ∀ p : ModifiedNSE.Mode d, ∑ j : Fin d, (p j:ℂ)*c p j = 0)
    (k p : ModifiedNSE.Mode d) (i : Fin d) :
    (∑ j : Fin d, c p j * ((k j-p j:ℤ):ℂ)) *
      ((2*Real.pi:ℝ):ℂ) * Complex.I * c (k-p) i =
    (Complex.I * ⟪angular k,vec c p⟫_ℂ) * c (k-p) i := by
  have h : (∑ j : Fin d, c p j * ((k j-p j:ℤ):ℂ)) =
      ∑ j : Fin d, (k j:ℂ)*c p j := by
    simp only [Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
    have hz : (∑ j : Fin d, c p j*(p j:ℂ)) = 0 := by
      simpa only [mul_comm] using divfree p
    rw [hz,sub_zero]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,angular_inner]
  change _ = (Complex.I * (((2*Real.pi:ℝ):ℂ) *
    ∑ j : Fin d, (k j:ℂ)*c p j)) * c (k-p) i
  ring

/-- The unprojected conservative convolution on the exact finite band
equals the original ModifiedNSE transport coefficient. -/
theorem finite_transport (N : ℕ) (c : ModifiedNSE.Coeff d)
    (divfree : ∀ p : ModifiedNSE.Mode d, ∑ j : Fin d, (p j:ℂ)*c p j = 0)
    (k : ModifiedNSE.Mode d) :
    (∑ p ∈ ModifiedNSE.unitModes d N,
      (Complex.I * ⟪angular k,vec c p⟫_ℂ) • vec c (k-p)) =
      WithLp.toLp 2 (ModifiedNSE.transportMode N c k) := by
  apply PiLp.ext
  intro i
  simp only [PiLp.sum_apply,PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul,
    vec,ModifiedNSE.transportMode]
  exact Finset.sum_congr rfl (fun p _ =>
    (advective_eq_conservative c divfree k p i).symm)

/-- The native counting-measure projected tensor integral reduces
to the finite sum of exactly the retained incoming modes. -/
theorem native_convolution_eq (N : ℕ) (c : ModifiedNSE.Coeff d)
    (support : ∀ p : ModifiedNSE.Mode d, p ∉ ModifiedNSE.unitModes d N →
      ∀ i : Fin d, c p i = 0)
    (divfree : ∀ p : ModifiedNSE.Mode d, ∑ j : Fin d, (p j:ℂ)*c p j = 0)
    (k : ModifiedNSE.Mode d) (hk : k ≠ 0) (i : Fin d) :
    (ProjectedTensor.integral Measure.count angular (vec c) (vec c) k) i =
      ModifiedNSE.lerayMode k (ModifiedNSE.transportMode N c k) i := by
  classical
  let f (p : ModifiedNSE.Mode d) :=
    ProjectedTensor.flux (angular k) (vec c p) (vec c (k-p))
  have hz (p : ModifiedNSE.Mode d) (hp : p ∉ ModifiedNSE.unitModes d N) :
      f p = 0 := by
    have hc : vec c p = 0 := by
      apply PiLp.ext
      intro j
      simp [vec,support p hp j]
    simp [f,hc,ProjectedTensor.flux]
  have hi : Integrable f Measure.count := by
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s:=ModifiedNSE.unitModes d N)
    intro p hp
    simp [hz p hp]
  have he : (∫ p, f p ∂Measure.count) =
      ∑ p ∈ ModifiedNSE.unitModes d N, f p := by
    rw [integral_countable hi]
    simp only [Measure.real_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    exact tsum_eq_sum hz
  change (∫ p, f p ∂Measure.count) i = _
  rw [he]
  have hsum : (∑ p ∈ ModifiedNSE.unitModes d N, f p) =
      ProjectedTensor.project (angular k)
        (∑ p ∈ ModifiedNSE.unitModes d N,
          (Complex.I*⟪angular k,vec c p⟫_ℂ) • vec c (k-p)) := by
    rw [map_sum]
    rfl
  rw [hsum,finite_transport N c divfree,project_eq_leray k hk] <;> rfl

end Algebra

section Native
variable (q : ℕ) (hom : Bool)
local notation "G" => FourierTrace.periodic (q+2) hom
local notation "s" => ((q:ℝ)/2)

theorem native_adv_coeff (u : H G) (N : ℕ)
    (c : ModifiedNSE.Coeff (q+2))
    (same : CriticalPeriodic.raw q hom u = vec c)
    (support : ∀ k, k ∉ ModifiedNSE.unitModes (q+2) N → ∀ i, c k i = 0)
    (divfree : ∀ k, ∑ j : Fin (q+2), (k j:ℂ)*c k j = 0)
    (k : FourierTrace.Lattice (q+2)) (i : Fin (q+2)) :
    coefficients G (s-1) (CriticalPeriodic.adv q hom u) k i =
      ModifiedNSE.lerayMode k.val (ModifiedNSE.transportMode N c k.val) i := by
  have h := Measure.ae_count_iff.mp
    (SpatialFlux.Periodic.coefficients_B q hom
      (SpectralInterpolation.middle G u) (SpectralInterpolation.middle G u)) k
  change coefficients G (s-1) (CriticalPeriodic.adv q hom u) k =
    ProjectedTensor.integral Measure.count (SpatialFlux.Periodic.k q)
      (CriticalPeriodic.raw q hom u) (CriticalPeriodic.raw q hom u) k.val at h
  rw [h,same]
  exact native_convolution_eq N c support divfree k.val k.property i

/-- The output cutoff at the calibrated native index has the same
nonlinear coefficient as the finite ODE, and exactly zero elsewhere. -/
theorem native_projected_adv_coeff (u : H G) (N : ℕ)
    (c : ModifiedNSE.Coeff (q+2))
    (same : CriticalPeriodic.raw q hom u = vec c)
    (support : ∀ k, k ∉ ModifiedNSE.unitModes (q+2) N → ∀ i, c k i = 0)
    (divfree : ∀ k, ∑ j : Fin (q+2), (k j:ℂ)*c k j = 0)
    (k : FourierTrace.Lattice (q+2)) (i : Fin (q+2)) :
    coefficients G (s-1)
      (StokesSpectrum.P G (bandIndex hom N) (CriticalPeriodic.adv q hom u)) k i =
    if k.val ∈ ModifiedNSE.unitModes (q+2) N then
      ModifiedNSE.lerayMode k.val (ModifiedNSE.transportMode N c k.val) i
    else 0 := by
  have h := Measure.ae_count_iff.mp (multiplier_ae G (FourierTrace.cut G (bandIndex hom N))
    (CriticalPeriodic.adv q hom u)) k
  have he := native_adv_coeff q hom u N c same support divfree k i
  unfold coefficients at he ⊢
  change (G.m k ^ (-(s-1)/2) •
    (StokesSpectrum.P G (bandIndex hom N) (CriticalPeriodic.adv q hom u)).val k) i = _
  rw [h]
  simp only [FourierTrace.cut,bandIndex_exact]
  split_ifs with hk
  · simpa only [one_smul] using he
  · simp

/-- Actual retained Fourier derivative, not a surrogate transport
equation. The slice u carries the very same tower coefficients at
order s+1. Both the viscous and projected terms are calibrated. -/
theorem tower_modal_derivative {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (u : H G)
    (same : CriticalPeriodic.raw q hom u = vec (g.coeff N t))
    (k : FourierTrace.Lattice (q+2))
    (hk : k.val ∈ ModifiedNSE.unitModes (q+2) N) (i : Fin (q+2)) :
    HasDerivWithinAt (fun z : ℝ => g.coeff N z k.val i)
      (-((ν*FourierTrace.latticeEigen k:ℝ):ℂ)*g.coeff N t k.val i -
        coefficients G (s-1)
          (StokesSpectrum.P G (bandIndex hom N) (CriticalPeriodic.adv q hom u)) k i)
      (Ici 0) t := by
  rw [native_projected_adv_coeff q hom u N (g.coeff N t) same
    (g.support N t ht) (g.solenoidal N t ht) k i,if_pos hk]
  have he : FourierTrace.latticeEigen k =
      (2*Real.pi)^2*(ModifiedNSE.latticeSq k.val:ℝ) := by
    unfold FourierTrace.latticeEigen ModifiedNSE.latticeSq
    push_cast
    ring
  rw [he]
  simpa only [ModifiedNSE.periodicGalerkinRhs,mul_assoc] using
    g.equation N t ht k.val hk i

end Native

section Slice

variable (q : ℕ) (hom : Bool)
local notation "G" => FourierTrace.periodic (q+2) hom
local notation "s" => ((q:ℝ)/2)

/-- A finite real solenoidal coefficient array has its actual weighted
Hilbert representative at any real order. The proof uses finite support
in the nonzero counting lattice, not a regularity assumption on a limit. -/
theorem finite_weighted_slice (r : ℝ) (N : ℕ)
    (c : ModifiedNSE.Coeff (q+2))
    (support : ∀ k, k ∉ ModifiedNSE.unitModes (q+2) N → ∀ i, c k i = 0)
    (reality : ∀ k i, c (-k) i = star (c k i))
    (divfree : ∀ k, ∑ j : Fin (q+2), (k j:ℂ)*c k j = 0) :
    ∃ u : H G, ∀ k : FourierTrace.Lattice (q+2),
      coefficients G r u k = vec c k.val := by
  classical
  let E : Set (FourierTrace.Lattice (q+2)) :=
    {k | k.val ∈ ModifiedNSE.unitModes (q+2) N}
  have hf : E.Finite := Set.Finite.of_injOn (f:=Subtype.val)
    (t:=(ModifiedNSE.unitModes (q+2) N : Set (ModifiedNSE.Mode (q+2))))
    (fun _ hk => hk) Subtype.val_injective.injOn
    (ModifiedNSE.unitModes (q+2) N).finite_toSet
  let raw (k : FourierTrace.Lattice (q+2)) := vec c k.val
  let w (k : FourierTrace.Lattice (q+2)) := G.m k^(r/2) • raw k
  have hw : MemLp w 2 G.μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable w).aestronglyMeasurable).mpr
    change Integrable (fun k => ‖w k‖^2) Measure.count
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s:=hf.toFinset)
    intro k hk
    have h : k.val ∉ ModifiedNSE.unitModes (q+2) N := by
      intro hi
      apply hk
      exact hf.mem_toFinset.mpr hi
    have hz : raw k = 0 := by
      apply PiLp.ext
      intro i
      simp [raw,vec,support k.val h i]
    simp [w,hz]
  have hr : ∀ᵐ k ∂G.μ,
      (∀ i, raw (G.reflect k) i = conj (raw k i)) ∧
        ∑ i, (G.coord k i:ℂ)*raw k i=0 := by
    apply ae_of_all
    intro k
    constructor
    · intro i
      simpa [raw,vec,FourierTrace.periodic,Complex.star_def] using reality k.val i
    · simpa [raw,vec,FourierTrace.periodic] using divfree k.val
  obtain ⟨u,hu⟩ := FourierTrace.of_coefficients G r raw hw hr
  exact ⟨u,fun k => Measure.ae_count_iff.mp hu k⟩

/-- The order s+1 representation of every actual tower slice exists. -/
theorem towerHigh_exists {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : H G, CriticalPeriodic.raw q hom u = vec (g.coeff N t) := by
  obtain ⟨u,hu⟩ := finite_weighted_slice q hom (s+1) N (g.coeff N t)
    (g.support N t ht) (g.reality N t ht) (g.solenoidal N t ht)
  refine ⟨u,?_⟩
  funext k
  by_cases hk : k=0
  · subst k
    rw [CriticalPeriodic.raw_zero]
    apply PiLp.ext
    intro i
    have h0 : (0 : ModifiedNSE.Mode (q+2)) ∉ ModifiedNSE.unitModes (q+2) N := by
      intro h
      exact ((mem_unitModes_iff (d:=q+2) (N:=N) 0).mp h).1 rfl
    simp [vec,g.support N t ht 0 h0 i]
  · exact (CriticalPeriodic.raw_sub q hom u ⟨k,hk⟩).trans (hu ⟨k,hk⟩)

def towerHigh {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) (t : ℝ) : H G :=
  if ht : 0 ≤ t then (towerHigh_exists q hom g N ht).choose else 0

theorem towerHigh_readout {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    CriticalPeriodic.raw q hom (towerHigh q hom g N t) = vec (g.coeff N t) := by
  rw [towerHigh,dif_pos ht]
  exact (towerHigh_exists q hom g N ht).choose_spec

/-- No independent spectral slice needs to be supplied by the caller:
the actual Galerkin curve itself determines the native modal derivative. -/
theorem tower_native_modal_equation {ν : ℝ} {a : ModifiedNSE.Coeff (q+2)}
    (g : ModifiedNSE.PeriodicGalerkinTower ν a) (N : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (k : FourierTrace.Lattice (q+2))
    (hk : k.val ∈ ModifiedNSE.unitModes (q+2) N) (i : Fin (q+2)) :
    HasDerivWithinAt (fun z : ℝ => g.coeff N z k.val i)
      (-((ν*FourierTrace.latticeEigen k:ℝ):ℂ)*g.coeff N t k.val i -
        coefficients G (s-1)
          (StokesSpectrum.P G (bandIndex hom N)
            (CriticalPeriodic.adv q hom (towerHigh q hom g N t))) k i)
      (Ici 0) t :=
  tower_modal_derivative q hom g N ht (towerHigh q hom g N t)
    (towerHigh_readout q hom g N ht) k hk i

end Slice

#check @tower_native_modal_equation
#check @finite_weighted_slice
#check @native_convolution_eq
#check @native_projected_adv_coeff
#check @tower_modal_derivative

end
end AttackOnStokes.Bridges.O6PeriodicModalEquation
