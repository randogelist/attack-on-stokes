import Spine.Bridges.O6PhysicalMidpoint
import Spine.Bridges.O2PeriodicKineticCalibration
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# O6: physical periodic planar prefix

The spatial calibration uses the real and imaginary parts of the actual
torus Fourier characters as tests for the native physical weak gradient.
Together with O2's Bessel estimates this proves the required Fourier
kinetic/gradient bounds, without assuming H¹ regularity of all traces or
choosing a different trajectory. The zero mode is omitted as in torusSq.

This source is a proof candidate; its own elaboration and the elaboration
of the imported O1/O2/O6 candidates require native compilation. Weak
existence is a separate input. No higher-dimensional fixed-law nonlinear
probability estimate is supplied.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O6PeriodicGradient

open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace BigOperators Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration
open O6PrefixExhaustion O6PhysicalMidpoint

noncomputable section

def character (d : ℕ) (k : Lattice d) (x : UnitAddTorus (Fin d)) : ℂ :=
  UnitAddTorus.mFourier k x

def frequency (d : ℕ) (k : Lattice d) (i : Fin d) : ℂ :=
  (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I)

theorem frequency_neg (d : ℕ) (k : Lattice d) (i : Fin d) :
    frequency d (-k) i = -frequency d k i := by
  simp [frequency, mul_neg]

private theorem circle_fourier_add (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x+y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- A literal local lift of the characters in the physical torus chart. -/
theorem character_translate (d : ℕ) (k : Lattice d)
    (x : UnitAddTorus (Fin d)) (z : Vec d) :
    character d k ((periodic d).translate x z) =
      character d k x * Complex.exp (∑ i : Fin d, frequency d k i * (z i : ℂ)) := by
  change (∏ i : Fin d, fourier (k i) (x i + (z i : AddCircle (1:ℝ)))) =
      (∏ i : Fin d, fourier (k i) (x i)) *
        Complex.exp (∑ i : Fin d, frequency d k i * (z i : ℂ))
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [circle_fourier_add, fourier_coe_apply]
  congr 2
  simp only [Complex.ofReal_one, div_one, frequency, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

theorem character_chart_smooth (d : ℕ) (k : Lattice d)
    (x : UnitAddTorus (Fin d)) :
    ContDiff ℝ ∞ (fun z : Vec d => character d k ((periodic d).translate x z)) := by
  simp_rw [character_translate]
  have h (i : Fin d) : ContDiff ℝ ∞ (fun z : Vec d => (z i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i).contDiff
  have hs : ContDiff ℝ ∞
      (fun z : Vec d => ∑ i : Fin d, frequency d k i * (z i : ℂ)) := by
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (h i)
  exact contDiff_const.mul (Complex.contDiff_exp.comp hs)

theorem character_line (d : ℕ) (k : Lattice d)
    (x : UnitAddTorus (Fin d)) (i : Fin d) (t : ℝ) :
    character d k ((periodic d).translate x (t • EuclideanSpace.single i 1)) =
      character d k x * Complex.exp (frequency d k i * (t : ℂ)) := by
  rw [character_translate]
  have he : (∑ j : Fin d, frequency d k j *
      (((t • EuclideanSpace.single i (1 : ℝ) : Vec d) j : ℝ) : ℂ)) =
        frequency d k i * (t : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single_apply]
    · intro j _ hj
      simp [EuclideanSpace.single_apply, hj]
    · simp
  rw [he]

/-- The derivative of the real-parameter translation, with the original
angular frequency normalization (including 2π). -/
theorem character_line_derivative (d : ℕ) (k : Lattice d)
    (x : UnitAddTorus (Fin d)) (i : Fin d) :
    HasDerivAt
      (fun t : ℝ => character d k ((periodic d).translate x
        (t • EuclideanSpace.single i 1)))
      (frequency d k i * character d k x) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => frequency d k i * (t : ℂ))
      (frequency d k i) 0 := by
    simpa using
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (frequency d k i)
  have he := ((Complex.hasDerivAt_exp
    (frequency d k i * ((0:ℝ):ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt hlin
  have he' : HasDerivAt
      (fun t : ℝ => Complex.exp (frequency d k i * (t : ℂ)))
      (frequency d k i) 0 := by
    simpa [Function.comp_def, smul_eq_mul] using he
  have h := he'.const_mul (character d k x)
  simp_rw [character_line]
  simpa only [mul_comm] using h

/-- Each real scalar part of a character times a fixed real coordinate
vector is an admissible compact smooth periodic test. -/
def vectorTest (d : ℕ) (k : Lattice d) (j : Fin d) (l : ℂ →L[ℝ] ℝ)
    (x : UnitAddTorus (Fin d)) : Vec d :=
  l (character d k x) • EuclideanSpace.basisFun (Fin d) ℝ j

theorem vectorTest_admissible (d : ℕ) (k : Lattice d) (j : Fin d)
    (l : ℂ →L[ℝ] ℝ) : test (periodic d) (vectorTest d k j l) := by
  refine ⟨isClosed_closure.isCompact, ?_⟩
  intro x
  exact (l.contDiff.comp (character_chart_smooth d k x)).smul contDiff_const

theorem vectorTest_dx (d : ℕ) (k : Lattice d) (i j : Fin d)
    (l : ℂ →L[ℝ] ℝ) (x : UnitAddTorus (Fin d)) :
    dx (periodic d) (vectorTest d k j l) i x =
      l (frequency d k i * character d k x) •
        EuclideanSpace.basisFun (Fin d) ℝ j := by
  exact ((l.hasFDerivAt.comp_hasDerivAt (character_line_derivative d k x i)).smul_const
    (EuclideanSpace.basisFun (Fin d) ℝ j)).deriv

/-- Integration by parts with one real coordinate and one scalar part of
the Fourier character. The raw representatives are changed only by the
a.e. equalities supplied by the actual weak witness. -/
theorem weak_character_test {d : ℕ}
    (u : Field (periodic d)) (g : Fin d → Field (periodic d))
    (v : UnitAddTorus (Fin d) → Vec d)
    (h : Fin d → UnitAddTorus (Fin d) → Vec d)
    (hu : (fun x => u x) =ᵐ[(periodic d).μ] v)
    (hg : ∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] h i)
    (weak : weakGradient (periodic d) v h)
    (k : Lattice d) (i j : Fin d) (l : ℂ →L[ℝ] ℝ) :
    (∫ x, l (character d k x) * g i x j ∂(periodic d).μ) =
      -(∫ x, l (frequency d k i * character d k x) * u x j
        ∂(periodic d).μ) := by
  have eq := weak i (vectorTest d k j l) (vectorTest_admissible d k j l)
  have eg : (∫ x, ⟪h i x, vectorTest d k j l x⟫_ℝ ∂(periodic d).μ) =
      ∫ x, l (character d k x) * g i x j ∂(periodic d).μ := by
    apply integral_congr_ae
    filter_upwards [hg i] with x hx
    rw [← hx]
    simp only [vectorTest, real_inner_smul_right, EuclideanSpace.inner_basisFun_real]
  have eu : (∫ x, ⟪v x, dx (periodic d) (vectorTest d k j l) i x⟫_ℝ
      ∂(periodic d).μ) =
      ∫ x, l (frequency d k i * character d k x) * u x j
        ∂(periodic d).μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [← hx, vectorTest_dx]
    simp only [real_inner_smul_right, EuclideanSpace.inner_basisFun_real]
  rw [← eg, ← eu]
  exact eq

private def coordinatePart (d : ℕ) (j : Fin d) (l : ℂ →L[ℝ] ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
  l.comp ((PiLp.proj 2 (fun _ : Fin d => ℂ) j).restrictScalars ℝ)

private theorem coordinatePart_smul (d : ℕ) (j : Fin d) (l : ℂ →L[ℝ] ℝ)
    (z : ℂ) (v : Vec d) :
    coordinatePart d j l (z • complexify d v) = l z * v j := by
  change l (z * (complexify d v) j) = _
  rw [complexify_coordinate, mul_comm z]
  change l (v j • z) = l z * v j
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Scalar readout of the physical coefficient equation, before combining
real and imaginary coordinates. Bochner integral commutation uses O2's
actual L² coefficient integrability theorem. -/
theorem coefficient_part {d : ℕ}
    (u : Field (periodic d)) (g : Fin d → Field (periodic d))
    (v : UnitAddTorus (Fin d) → Vec d)
    (h : Fin d → UnitAddTorus (Fin d) → Vec d)
    (hu : (fun x => u x) =ᵐ[(periodic d).μ] v)
    (hg : ∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] h i)
    (weak : weakGradient (periodic d) v h)
    (k : Lattice d) (i j : Fin d) (l : ℂ →L[ℝ] ℝ) :
    l ((torusFourier d (g i) k) j) =
      -l ((frequency d (-k) i • torusFourier d u k) j) := by
  let L := coordinatePart d j l
  let c := frequency d (-k) i
  let f (x : UnitAddTorus (Fin d)) :=
    UnitAddTorus.mFourier (-k) x • complexify d (u x)
  let fG (x : UnitAddTorus (Fin d)) :=
    UnitAddTorus.mFourier (-k) x • complexify d (g i x)
  have hf : Integrable f (periodic d).μ := fourier_integrable d u k
  have hfg : Integrable fG (periodic d).μ := fourier_integrable d (g i) k
  have hfc : Integrable (fun x => c • f x) (periodic d).μ := hf.const_smul c
  have eg : l ((torusFourier d (g i) k) j) =
      ∫ x, l (character d (-k) x) * g i x j ∂(periodic d).μ := by
    change L (∫ x, fG x ∂(periodic d).μ) = _
    rw [← L.integral_comp_comm hfg]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => coordinatePart_smul d j l _ _)
  have eu : l ((c • torusFourier d u k) j) =
      ∫ x, l (c * character d (-k) x) * u x j ∂(periodic d).μ := by
    change L (c • (∫ x, f x ∂(periodic d).μ)) = _
    rw [← integral_smul, ← L.integral_comp_comm hfc]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change coordinatePart d j l
        (c • (character d (-k) x • complexify d (u x))) = _
      rw [smul_smul, coordinatePart_smul])
  rw [eg, eu]
  exact weak_character_test u g v h hu hg weak (-k) i j l

/-- Actual distributional first derivatives have the registered periodic
Fourier multipliers. No independent gradient readout is assumed. -/
theorem gradient_readout_of_weakGradient {d : ℕ}
    (u : Field (periodic d)) (g : Fin d → Field (periodic d))
    (v : UnitAddTorus (Fin d) → Vec d)
    (h : Fin d → UnitAddTorus (Fin d) → Vec d)
    (hu : (fun x => u x) =ᵐ[(periodic d).μ] v)
    (hg : ∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] h i)
    (weak : weakGradient (periodic d) v h) :
    GradientReadout d u g := by
  intro i k
  apply PiLp.ext
  intro j
  have hr := coefficient_part u g v h hu hg weak k i j Complex.reCLM
  have hi := coefficient_part u g v h hu hg weak k i j Complex.imCLM
  rw [frequency_neg, neg_smul] at hr hi
  simp only [PiLp.neg_apply, map_neg, neg_neg] at hr hi
  exact Complex.ext hr hi

/-- On the original periodic LH path the real derivative representative
is the one from the supplied physical weak-gradient witness. -/
theorem native_gradient_readout (d : ℕ) (ν : ℝ) : NativeGradientReadout d ν := by
  intro a p
  filter_upwards [p.2.gradient, ae_restrict_mem measurableSet_Ici] with t ht ht0
  let g : Fin d → Field (periodic d) := fun i =>
    (ht.1 i).toLp (p.2.grad t i)
  have hg (i : Fin d) : (fun x => g i x) =ᵐ[(periodic d).μ] p.2.grad t i :=
    (ht.1 i).coeFn_toLp
  exact ⟨g, hg, gradient_readout_of_weakGradient (p.1 t) g (p.2.raw t)
    (p.2.grad t) (p.2.represents t ht0) hg ht.2⟩

theorem torusSq_zero_le (d : ℕ) (u : Field (periodic d)) :
    torusSq d 0 u ≤ ENNReal.ofReal (‖u‖^2) := by
  rw [torusSq_modes, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d 0 u k)]
  exact ENNReal.ofReal_le_ofReal (native_bessel d u F)

theorem periodic_planar_calibration (ν : ℝ) (a : Field (periodic 2))
    (p : LHPath (periodic 2) ν a) (H : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 H),
      (torusSq 2 1 (p.1 t))^2 ≤
        ENNReal.ofReal (‖p.1 t‖^2 * dissip (periodic 2) p.2.grad t) := by
  have sub : Icc (0:ℝ) H ⊆ Ici 0 := fun _ h => h.1
  filter_upwards [(native_gradient_readout 2 ν a p).filter_mono
    (ae_mono (Measure.restrict_mono sub le_rfl))] with t ht
  obtain ⟨g, same, G⟩ := ht
  have hgrad := lowCharge_le_gradient 2 2 le_rfl (p.1 t) g G
  rw [gradient_norm_readout g (p.2.grad t) same] at hgrad
  calc
    _ ≤ torusSq 2 0 (p.1 t) * torusSq 2 2 (p.1 t) :=
      torusSq_midpoint 2 0 (p.1 t)
    _ ≤ ENNReal.ofReal (‖p.1 t‖^2) *
        ENNReal.ofReal (dissip (periodic 2) p.2.grad t) :=
      mul_le_mul' (torusSq_zero_le 2 (p.1 t)) hgrad
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm

/-- Planar O6 on the actual torus field and midpoint charge, with only
weak existence left as an input. In particular no statistical estimate
or Fourier-gradient calibration hypothesis remains in this statement. -/
theorem O6_PERIODIC_PLANAR_PREFIX
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (ν : ℝ) (hν : 0 < ν) (datum : S → Field (periodic 2))
    (existsPath : ∀ a : S, Nonempty (LHPath (periodic 2) ν (datum a))) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath (periodic 2) ν (datum a),
      action (periodic 2) (torusSq 2 1) ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  apply Eventually.of_forall
  intro a n
  obtain ⟨p⟩ := existsPath a
  have hn : 0 ≤ horizon n := by unfold horizon; positivity
  exact ⟨p, (energy_only_action_bound (periodic 2) (torusSq 2 1) hν p hn
    (periodic_planar_calibration ν (datum a) p (horizon n))).trans_lt ENNReal.ofReal_lt_top⟩

/-- Both planar physical domains have exactly the O6 finite-prefix input.
This assembles the two native receivers, without replacing the prescribed
smooth law or imposing a finite-action hypothesis. -/
theorem O6_PLANAR_PREFIX_ALL_DOMAINS
    (dom : Domain) {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (ν : ℝ) (hν : 0 < ν) (datum : S → Field (model 2 dom))
    (existsPath : ∀ a : S, Nonempty (LHPath (model 2 dom) ν (datum a))) :
    ∀ᵐ a ∂μ, ∀ n : ℕ, ∃ p : LHPath (model 2 dom) ν (datum a),
      action (model 2 dom) (midpoint 2 dom) ν p.1 (Icc 0 (horizon n)) < ⊤ := by
  cases dom
  · exact O6_PERIODIC_PLANAR_PREFIX μ ν hν datum existsPath
  · exact O6_EUCLIDEAN_PLANAR_PREFIX μ ν hν datum existsPath

#check @native_gradient_readout
#check @O6_PERIODIC_PLANAR_PREFIX
#check @O6_PLANAR_PREFIX_ALL_DOMAINS

end
end AttackOnStokes.Bridges.O6PeriodicGradient
