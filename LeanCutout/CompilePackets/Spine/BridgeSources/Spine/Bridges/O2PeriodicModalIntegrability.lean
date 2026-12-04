import Spine.Bridges.O2PeriodicModalTests
import Spine.Bridges.WeakTime
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# O2: integrable physical modal forcing and continuous modal traces

The actual Fourier coefficient is weakly continuous in time because its
real and imaginary coordinate readouts are fixed real L² test pairings.
Each nonlinear mode has a genuine integrable spatial density controlled
by kinetic energy alone. Joint a.e. measurability of Witness.raw yields
time measurability of the original mode force by Fubini, without a new
solution or any critical Sobolev membership.

The final primitive receiver assumes only the distributional time
equation for this specific physical mode, which still has to be derived
formally from the solenoidal tests of O2PeriodicModalTests. No assertion
of high-dimensional depletion or native compiler success is made.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicModalIntegrability

open MeasureTheory Set Filter Function
open scoped ENNReal Interval BigOperators InnerProductSpace Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicGradientReadout O2PeriodicModalTests

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private instance torusFinite (d : ℕ) : IsFiniteMeasure (periodic d).μ := by
  change IsFiniteMeasure (volume : Measure (Torus d))
  infer_instance

abbrev CVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

private theorem character_continuous (d : ℕ) (k : Lattice d) :
    Continuous (character d k) :=
  (UnitAddTorus.mFourier (-k)).continuous

private theorem character_bound (d : ℕ) (k : Lattice d) (x : Torus d) :
    ‖character d k x‖ ≤ 1 := by
  simpa only [character, UnitAddTorus.mFourier_norm] using
    (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x

/-- Weak continuity against fixed L² spatial tests implies continuity
of each real scalar Fourier coordinate. -/
theorem coordinate_pairing_continuous {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (φ : Torus d → ℝ)
    (hφ : Continuous φ) (j : Fin d) :
    ContinuousOn (fun t => ∫ x, φ x * p.1 t x j ∂(periodic d).μ) (Ici 0) := by
  let ψ : Torus d → Vec d := fun x => φ x • EuclideanSpace.single j 1
  have hc : Continuous ψ := hφ.smul continuous_const
  have hp : MemLp ψ 2 (periodic d).μ :=
    (hc.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
      (periodic d).μ).mono_exponent (by simp)
  let v : Field (periodic d) := hp.toLp ψ
  apply (p.2.weakContinuous v).congr
  intro t _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  have hv : v x = ψ x := hx
  rw [hv]
  simp [ψ, inner_smul_right, EuclideanSpace.inner_single_right]

theorem modal_continuous {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) :
    ContinuousOn (fun t => torusFourier d (p.1 t) k) (Ici 0) := by
  have R (j : Fin d) :
      ContinuousOn (fun t => ((torusFourier d (p.1 t) k) j).re) (Ici 0) := by
    simp_rw [coefficient_re]
    exact coordinate_pairing_continuous p (realChar d k)
      (Complex.continuous_re.comp (character_continuous d k)) j
  have I (j : Fin d) :
      ContinuousOn (fun t => ((torusFourier d (p.1 t) k) j).im) (Ici 0) := by
    simp_rw [coefficient_im]
    exact coordinate_pairing_continuous p (imagChar d k)
      (Complex.continuous_im.comp (character_continuous d k)) j
  have C (j : Fin d) :
      ContinuousOn (fun t => (torusFourier d (p.1 t) k) j) (Ici 0) := by
    have H := (Complex.continuous_ofReal.comp_continuousOn (R j)).add
      ((Complex.continuous_ofReal.comp_continuousOn (I j)).mul
        (continuousOn_const (c:=Complex.I)))
    apply H.congr
    intro t _
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have H : ContinuousOn (fun t => fun j : Fin d => (torusFourier d (p.1 t) k) j)
      (Ici 0) := continuousOn_pi.mpr C
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp_continuousOn H

theorem modal_bound (d : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    ‖torusFourier d a k‖ ≤ ‖a‖ := by
  classical
  have h := vector_bessel d a ({k} : Finset (Lattice d))
  simp only [Finset.sum_singleton] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- The actual negative convection coefficient, before multiplication
by -i, written as a continuous spatial function of the point velocity. -/
def forceDensity (d : ℕ) (k : Lattice d) (x : Torus d) (v : Vec d) : CVec d :=
  character d k x • complexify d
    (⟪(2 * Real.pi : ℝ) • latticeVector d k,v⟫_ℝ • v)

theorem forceDensity_continuous (d : ℕ) (k : Lattice d) :
    Continuous (fun z : Torus d × Vec d => forceDensity d k z.1 z.2) := by
  unfold forceDensity
  exact ((character_continuous d k).comp continuous_fst).smul
    ((complexify d).continuous.comp
      ((continuous_const.inner continuous_snd).smul continuous_snd))

theorem forceDensity_bound (d : ℕ) (k : Lattice d) (x : Torus d) (v : Vec d) :
    ‖forceDensity d k x v‖ ≤ waveRadius d k * ‖v‖^2 := by
  have hw : ‖(2 * Real.pi : ℝ) • latticeVector d k‖ = waveRadius d k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rfl
  unfold forceDensity
  rw [norm_smul,complexify_norm,norm_smul]
  calc
    _ ≤ 1 * (‖⟪(2 * Real.pi : ℝ) • latticeVector d k,v⟫_ℝ‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (character_bound d k x)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ 1 * ((waveRadius d k * ‖v‖) * ‖v‖) := by
      have h := norm_inner_le_norm ((2 * Real.pi : ℝ) • latticeVector d k) v
      rw [hw] at h
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg v)
    _ = _ := by ring

/-- No totalized undefined spatial integral is used in the modal force. -/
theorem forceDensity_integrable (d : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    Integrable (fun x => forceDensity d k x (a x)) (periodic d).μ := by
  have ha := Lp.memLp a
  have hi := (ha.integrable_norm_pow (p:=2) (by decide)).const_mul (waveRadius d k)
  apply hi.mono'
  · exact (forceDensity_continuous d k).comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.prodMk ha.aestronglyMeasurable)
  · exact .of_forall fun x => forceDensity_bound d k x (a x)

/-- A fixed mode's nonlinear forcing is controlled by kinetic energy.
This does not yield summability over all modes. -/
theorem convForce_bound (d : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    ‖convForce d a k‖ ≤ waveRadius d k * ‖a‖^2 := by
  have hi := ((Lp.memLp a).integrable_norm_pow (p:=2) (by decide)).const_mul
    (waveRadius d k)
  unfold convForce
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  change ‖∫ x, forceDensity d k x (a x) ∂(periodic d).μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖forceDensity d k x (a x)‖ ∂(periodic d).μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, waveRadius d k * ‖a x‖^2 ∂(periodic d).μ :=
      integral_mono_ae (forceDensity_integrable d a k).norm hi
        (.of_forall fun x => forceDensity_bound d k x (a x))
    _ = _ := by rw [integral_const_mul, ← norm_sq_physical]

/-- Fubini measurability on the original raw weak velocity; representative
agreement identifies the result with the exact native L² modal force. -/
theorem convForce_time_measurable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) :
    AEStronglyMeasurable (fun t => convForce d (p.1 t) k)
      (volume.restrict (Ici (0:ℝ))) := by
  let μ := volume.restrict (Ici (0:ℝ))
  have hr : AEStronglyMeasurable (fun z : ℝ × Torus d =>
      p.2.raw z.1 z.2) (μ.prod (periodic d).μ) := p.2.measurableRaw
  have hd : AEStronglyMeasurable
      (fun z : ℝ × Torus d => forceDensity d k z.2 (p.2.raw z.1 z.2))
      (μ.prod (periodic d).μ) :=
    (forceDensity_continuous d k).comp_aestronglyMeasurable
      (measurable_snd.aestronglyMeasurable.prodMk hr)
  have H := hd.integral_prod_right'
  have H' := H.const_smul (-Complex.I)
  apply H'.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with t ht
  change (-Complex.I) • (∫ x, forceDensity d k x (p.2.raw t x)
    ∂(periodic d).μ) = convForce d (p.1 t) k
  unfold convForce
  congr 1
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht] with x hx
  change forceDensity d k x (p.2.raw t x) =
    forceDensity d k x (p.1 t x)
  rw [hx]

theorem convForce_time_integrable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (k : Lattice d)
    {S T : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => convForce d (p.1 t) k) (Icc S T) := by
  have sub : Icc S T ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have hm := (convForce_time_measurable p k).mono_measure
    (Measure.restrict_mono sub le_rfl)
  have hi : IntegrableOn (fun _ : ℝ => waveRadius d k * ‖a‖^2) (Icc S T) :=
    integrableOn_const (by simp)
  apply hi.mono' hm
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  exact (convForce_bound d (p.1 t) k).trans
    (mul_le_mul_of_nonneg_left (path_kinetic p hν (sub ht)) (waveRadius_nonneg d k))

/-- The physical projected modal right-hand side. -/
def modalRHS (d : ℕ) (ν : ℝ) (u : ℝ → Field (periodic d))
    (k : Lattice d) (t : ℝ) : CVec d :=
  modeProject d k (convForce d (u t) k) -
    (ν * waveRadius d k ^ 2) • torusFourier d (u t) k

theorem modalRHS_integrable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (k : Lattice d)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (modalRHS d ν p.1 k) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hF := convForce_time_integrable p hν k (S:=0) (T:=T) le_rfl
  have hP := (modeProject d k).integrable_comp hF
  have hZ : IntegrableOn (fun t => torusFourier d (p.1 t) k) (Icc 0 T) :=
    ((modal_continuous p k).mono Icc_subset_Ici_self).integrableOn_Icc
  exact hP.sub (hZ.smul (ν * waveRadius d k ^ 2))

/-- Once the native solenoidal weak momentum tests have supplied the
distributional modal equation, the original continuous coefficient
equals its absolutely continuous primitive at every point of the slab,
including the exact endpoints. -/
theorem modal_primitive_of_weak {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (k : Lattice d)
    {T : ℝ} (hT : 0 < T)
    (weak : WeakTime.WeakDerivativeOn T
      (fun t => torusFourier d (p.1 t) k) (modalRHS d ν p.1 k)) :
    ∃ c : CVec d, let y (t : ℝ) := c + ∫ r in 0..t, modalRHS d ν p.1 k r
      AbsolutelyContinuousOnInterval y 0 T ∧
      EqOn (fun t => torusFourier d (p.1 t) k) y (Icc 0 T) ∧
      ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (modalRHS d ν p.1 k r) r := by
  have hc := (modal_continuous p k).mono (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=T))
  obtain ⟨c,hac,hae,hd⟩ := WeakTime.primitive_rep hT
    (hc.intervalIntegrable_of_Icc hT.le) (modalRHS_integrable p hν k hT.le) weak
  have hy : ContinuousOn (fun t => c + ∫ r in 0..t, modalRHS d ν p.1 k r) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hac.continuousOn
  have eq := Measure.eqOn_of_ae_eq hae hc hy (by
    rw [interior_Icc,closure_Ioo hT.ne] <;> exact Subset.rfl)
  exact ⟨c,hac,eq,hd⟩

#check @modal_continuous
#check @convForce_bound
#check @convForce_time_integrable
#check @modal_primitive_of_weak

end
end AttackOnStokes.Bridges.O2PeriodicModalIntegrability
