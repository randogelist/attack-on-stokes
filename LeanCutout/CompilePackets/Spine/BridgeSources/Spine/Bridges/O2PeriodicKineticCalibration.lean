import Spine.Bridges.O2PeriodicSignedWork
import Spine.Bridges.FourierScale
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# O2: periodic kinetic and gradient Fourier calibration

Use Mathlib's actual scalar multivariate Parseval theorem, not an abstract
spectral norm comparison, for the physical vector Fourier coefficients of
WeakQFDimensional.torusFourier. The local probability Haar measure matches
EnergyPath.periodic exactly.

The gradient coefficient readout is isolated as the remaining spatial
weak-derivative calibration. Its analytic identity follows by testing the
weak gradient with real and imaginary parts of the Fourier characters;
the native proof of admissibility and differentiation of those tests is
not supplied by this module. The low-dimensional admission receiver has
only that remaining calibration input.

This is a source candidate, not native compiler or certification evidence.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicKineticCalibration

open MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM O2PeriodicSignedWork

noncomputable section

-- Exactly the normalization used locally by AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem torus_measure (d : ℕ) :
    (periodic d).μ = (volume : Measure (UnitAddTorus (Fin d))) := rfl

private instance torusFinite (d : ℕ) : IsFiniteMeasure (periodic d).μ := by
  rw [torus_measure]
  infer_instance

private def coord (d : ℕ) (i : Fin d) : Vec d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)

private def coordField (d : ℕ) (a : Field (periodic d)) (i : Fin d) :
    Lp ℂ 2 (periodic d).μ := (coord d i).compLp a

theorem complexify_coordinate (d : ℕ) (v : Vec d) (i : Fin d) :
    (complexify d v) i = (v i : ℂ) := rfl

theorem complexify_norm (d : ℕ) (v : Vec d) : ‖complexify d v‖ = ‖v‖ := by
  have H : ‖complexify d v‖^2 = ‖v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ),
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]
    simp only [complexify_coordinate, Complex.norm_real]
  exact le_antisymm (le_of_sq_le_sq H.le (norm_nonneg v))
    (le_of_sq_le_sq H.ge (norm_nonneg (complexify d v)))

private theorem character_bound (d : ℕ) (k : Lattice d)
    (x : UnitAddTorus (Fin d)) : ‖UnitAddTorus.mFourier k x‖ ≤ 1 := by
  simpa only [UnitAddTorus.mFourier_norm] using
    (UnitAddTorus.mFourier k).norm_coe_le_norm x

/-- Each physical coefficient is an ordinary Bochner integral; its
integrability follows from the actual finite-volume L² datum. -/
theorem fourier_integrable (d : ℕ) (a : Field (periodic d)) (k : Lattice d) :
    Integrable (fun x => UnitAddTorus.mFourier (-k) x • complexify d (a x))
      (periodic d).μ := by
  have ha := Lp.memLp a
  have hi : Integrable (fun x => ‖a x‖) (periodic d).μ :=
    ha.norm.integrable (by norm_num)
  apply hi.mono'
  · exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
      ((complexify d).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable)
  · exact .of_forall fun x => by
      rw [norm_smul, complexify_norm]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (character_bound d (-k) x) (norm_nonneg (a x))

/-- The ith physical vector coefficient is exactly the scalar Fourier
coefficient used by Mathlib, with no change of frequency or Haar measure. -/
theorem coefficient_coordinate (d : ℕ) (a : Field (periodic d)) (i : Fin d)
    (k : Lattice d) :
    (torusFourier d a k) i =
      UnitAddTorus.mFourierCoeff (coordField d a i) k := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ : Fin d => ℂ) i
  change L (∫ x, UnitAddTorus.mFourier (-k) x • complexify d (a x)
      ∂(periodic d).μ) = _
  rw [← L.integral_comp_comm (fourier_integrable d a k)]
  unfold UnitAddTorus.mFourierCoeff
  rw [← torus_measure d]
  apply integral_congr_ae
  filter_upwards [(coord d i).coeFn_compLp a] with x hx
  change L (UnitAddTorus.mFourier (-k) x • complexify d (a x)) =
    UnitAddTorus.mFourier (-k) x • (coordField d a i) x
  rw [map_smul]
  change UnitAddTorus.mFourier (-k) x • (complexify d (a x)) i = _
  rw [complexify_coordinate]
  have h : (coordField d a i) x = (a x i : ℂ) := hx
  rw [h]

theorem norm_sq_physical (d : ℕ) (a : Field (periodic d)) :
    ‖a‖^2 = ∫ x, ‖a x‖^2 ∂(periodic d).μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Scalar Bessel bound with the actual physical coordinate on the right. -/
theorem scalar_bessel (d : ℕ) (a : Field (periodic d))
    (i : Fin d) (F : Finset (Lattice d)) :
    (∑ k ∈ F, ‖(torusFourier d a k) i‖^2) ≤
      ∫ x, ‖a x i‖^2 ∂(periodic d).μ := by
  have H := UnitAddTorus.hasSum_sq_mFourierCoeff (coordField d a i)
  have B := sum_le_hasSum F (fun k _ => sq_nonneg
      ‖UnitAddTorus.mFourierCoeff (coordField d a i) k‖) H
  simp_rw [coefficient_coordinate] 
  apply B.trans_eq
  rw [← torus_measure d]
  apply integral_congr_ae
  filter_upwards [(coord d i).coeFn_compLp a] with x hx
  have h : (coordField d a i) x = (a x i : ℂ) := hx
  rw [h, Complex.norm_real]

/-- Native vector Bessel estimate, with the exact coefficient convention
already used by O2's weighted finite-mode argument. -/
theorem vector_bessel (d : ℕ) (a : Field (periodic d))
    (F : Finset (Lattice d)) :
    (∑ k ∈ F, ‖torusFourier d a k‖^2) ≤ ‖a‖^2 := by
  classical
  have hi (i : Fin d) : Integrable (fun x => ‖a x i‖^2) (periodic d).μ := by
    have H := (Lp.memLp a).continuousLinearMap_comp
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i)
    exact H.integrable_norm_pow (p:=2) (by decide)
  calc
    _ = ∑ i : Fin d, ∑ k ∈ F, ‖(torusFourier d a k) i‖^2 := by
      simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℂ)]
      rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin d, ∫ x, ‖a x i‖^2 ∂(periodic d).μ :=
      Finset.sum_le_sum (fun i _ => scalar_bessel d a i F)
    _ = ∫ x, ∑ i : Fin d, ‖a x i‖^2 ∂(periodic d).μ :=
      (integral_finsetSum Finset.univ (fun i _ => hi i)).symm
    _ = ‖a‖^2 := by
      rw [norm_sq_physical]
      simp_rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]

/-- Removes FiniteBalance.bessel from the genuinely analytical
finite-mode requirements. Valid for every physical L² field. -/
theorem native_bessel (d : ℕ) (a : Field (periodic d))
    (F : Finset (Lattice d)) : finiteSq d 0 F a ≤ ‖a‖^2 := by
  classical
  apply le_trans _ (vector_bessel d a F)
  unfold finiteSq
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = 0
  · simpa only [modeSq, hk, if_true] using sq_nonneg ‖torusFourier d a k‖
  · simp [modeSq, hk]

/-- Spatial weak-derivative Fourier readout, for the actual L²
representatives of each derivative. -/
def GradientReadout (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d)) : Prop :=
  ∀ (i : Fin d) (k : Lattice d),
    torusFourier d (g i) k =
      (((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I) • torusFourier d a k

theorem waveRadius_sq (d : ℕ) (k : Lattice d) :
    waveRadius d k ^ 2 = ∑ i : Fin d, (2 * Real.pi * (k i : ℝ))^2 := by
  unfold waveRadius
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (2 * Real.pi)^2 * ‖(k i : ℝ)‖^2 = _
  rw [Real.norm_eq_abs, sq_abs]
  ring

theorem gradient_bessel (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d)) (G : GradientReadout d a g)
    (F : Finset (Lattice d)) :
    finiteSq d 2 F a ≤ ∑ i : Fin d, ‖g i‖^2 := by
  classical
  have eq (k : Lattice d) :
      modeSq d 2 a k = ∑ i : Fin d, modeSq d 0 (g i) k := by
    by_cases hk : k = 0
    · simp [modeSq, hk]
    · simp only [modeSq, hk, if_false, pow_zero, one_mul]
      rw [waveRadius_sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [G i k, norm_smul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold finiteSq
  simp_rw [eq]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun i _ => native_bessel d (g i) F)

/-- A nonzero integer frequency has angular radius at least one.
We deliberately use a nonsharp constant for the low-dimensional receiver. -/
theorem waveRadius_one (d : ℕ) {k : Lattice d} (hk : k ≠ 0) :
    1 ≤ waveRadius d k := by
  have hex : ∃ i : Fin d, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hex
  have hInt : k i ≤ -1 ∨ 1 ≤ k i := by omega
  have habs : 1 ≤ |(k i : ℝ)| := by
    rcases hInt with h | h
    · have h' : (k i : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (k i : ℝ) ≤ 0)]
      linarith
    · have h' : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast h
      exact h'.trans (le_abs_self _)
  have hs : ‖(latticeVector d k) i‖^2 ≤ ‖latticeVector d k‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ)]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(latticeVector d k) j‖)
      (Finset.mem_univ i)
  change ‖(k i : ℝ)‖^2 ≤ ‖latticeVector d k‖^2 at hs
  rw [Real.norm_eq_abs] at hs
  have hn : 1 ≤ ‖latticeVector d k‖ := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) habs 2
    exact le_of_sq_le_sq (hsq.trans hs) (norm_nonneg (latticeVector d k))
  exact hn.trans (le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi)

theorem lowCharge_le_gradient (d m : ℕ) (hm : m ≤ 2)
    (a : Field (periodic d)) (g : Fin d → Field (periodic d))
    (G : GradientReadout d a g) :
    torusSq d m a ≤ ENNReal.ofReal (∑ i : Fin d, ‖g i‖^2) := by
  classical
  rw [torusSq_modes, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => modeSq_nonneg d m a k)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (gradient_bessel d a g G F)
  unfold finiteSq
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = 0
  · simp [modeSq, hk]
  · simp only [modeSq, hk, if_false]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (waveRadius_one d hk) hm)
      (sq_nonneg _)

/-- The physical gradient fields are read at the same weak trace. This
is the only spatial calibration still assumed in the d<=4 receiver. -/
def NativeGradientReadout (d : ℕ) (ν : ℝ) : Prop :=
  ∀ (a : Field (periodic d)) (p : LHPath (periodic d) ν a),
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∃ g : Fin d → Field (periodic d),
        (∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] p.2.grad t i) ∧
        GradientReadout d (p.1 t) g

theorem gradient_norm_readout {d : ℕ}
    (g : Fin d → Field (periodic d))
    (h : Fin d → UnitAddTorus (Fin d) → Vec d)
    (same : ∀ i, (fun x => g i x) =ᵐ[(periodic d).μ] h i) :
    (∑ i : Fin d, ‖g i‖^2) =
      ∫ x, ∑ i : Fin d, ‖h i x‖^2 ∂(periodic d).μ := by
  classical
  have hi (i : Fin d) : Integrable (fun x => ‖g i x‖^2) (periodic d).μ :=
    (Lp.memLp (g i)).integrable_norm_pow (p:=2) (by decide)
  calc
    _ = ∑ i : Fin d, ∫ x, ‖g i x‖^2 ∂(periodic d).μ := by simp_rw [norm_sq_physical]
    _ = ∫ x, ∑ i : Fin d, ‖g i x‖^2 ∂(periodic d).μ :=
      (integral_finsetSum Finset.univ (fun i _ => hi i)).symm
    _ = _ := by
      apply integral_congr_ae
      have hs : ∀ᵐ x ∂(periodic d).μ, ∀ i : Fin d, g i x = h i x :=
        ae_all_iff.mpr same
      filter_upwards [hs] with x hx
      simp_rw [hx]

/-- The native energy inequality then supplies the critical admission
operator for all periodic dimensions two, three and four, with one
common strict margin for all LH paths. No nonlinear work estimate is used. -/
theorem O2_PERIODIC_ADMISSION_LE_FOUR_OF_GRADIENT_READOUT
    (d : ℕ) (hd : 2 ≤ d) (hd4 : d ≤ 4)
    (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (calibration : NativeGradientReadout d ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a _
  let b : ℝ := ((ν / (2 * D))^2) / 2
  let E : ℝ := ‖a‖^2 / (2 * ν)
  let T : ℝ := 2 * (E + 1) / b
  have hb : 0 < b := by dsimp [b]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have htime : T/2*b = E+1 := by dsimp [T]; field_simp [hb.ne'] <;> ring
  have hsmall : ENNReal.ofReal b < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change ((ν / (2*D))^2)/2 < _
    nlinarith only [show 0 < (ν / (2*D))^2 by positivity]
  refine ⟨T, hT, (Q_le_of_uniform_late_cap hT hb.le ?_).trans_lt hsmall⟩
  intro p
  let f := dissip (periodic d) p.2.grad
  have sub : Ioo (T/2) T ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨(lt_trans (by positivity : 0 < T/2) ht.1).le, ht.2.le⟩
  have sub0 : Ioo (T/2) T ⊆ Ici (0 : ℝ) := fun t ht => (sub ht).1
  have fi : IntegrableOn f (Icc 0 T) := p.2.finiteDissipation T hT.le
  have fpos (t : ℝ) : 0 ≤ f t :=
    integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have dom : ∀ᵐ t ∂volume.restrict (Ioo (T/2) T),
      torusSq d (d-2) (p.1 t) ≤ ENNReal.ofReal (f t) := by
    filter_upwards [(calibration a p).filter_mono
      (ae_mono (Measure.restrict_mono sub0 le_rfl))] with t ht
    obtain ⟨g, same, G⟩ := ht
    have H := lowCharge_le_gradient d (d-2) (by omega) (p.1 t) g G
    rw [gradient_norm_readout g (p.2.grad t) same] at H
    exact H
  have hbudget : (∫ t in Icc 0 T, f t) ≤ E := by
    apply (le_div_iff₀ (by positivity : 0 < 2*ν)).mpr
    have h := p.2.energy T hT.le
    change ‖p.1 T‖^2 + 2*ν*(∫ r in Icc 0 T, f r) ≤ ‖a‖^2 at h
    nlinarith only [h, sq_nonneg ‖p.1 T‖]
  have hlate : (∫ t in Ioo (T/2) T, f t) ≤ E :=
    (setIntegral_mono_set fi (.of_forall fpos) (.of_forall fun _ h => sub h)).trans hbudget
  calc
    _ ≤ ∫⁻ t in Ioo (T/2) T, ENNReal.ofReal (f t) := lintegral_mono_ae dom
    _ = ENNReal.ofReal (∫ t in Ioo (T/2) T, f t) :=
      (ofReal_integral_eq_lintegral_ofReal (fi.mono_set sub) (.of_forall fpos)).symm
    _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal hlate
    _ ≤ ENNReal.ofReal (T/2*b) := ENNReal.ofReal_le_ofReal (by rw [htime]; linarith)

#check @native_bessel
#check @gradient_bessel
#check @O2_PERIODIC_ADMISSION_LE_FOUR_OF_GRADIENT_READOUT

end
end AttackOnStokes.Bridges.O2PeriodicKineticCalibration
