import Spine.Bridges.O6PeriodicTestJets
import Spine.Bridges.O3FiniteRankTests
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# O6: literal solenoidal Fourier test polynomial

The smooth time-dependent coefficients are differentiated under the
original probability Haar integral. Their first jets are exactly the
coefficients of the actual physical test jets, with a common finite
cutoff and no missing zero mode.

The real and imaginary coefficient vectors are transverse. A fixed
orthogonally projected coordinate basis at each frequency decomposes
the polynomial into the already registered separated Fourier tests.
The coefficients are smooth with compact time support. No independent
solenoidal approximation or test-density assumption is introduced.

The subsequent integrated momentum-limit receiver still needs to
be assembled. Source preparation only; no native pass is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicTestPolynomial

open MeasureTheory Set Filter Function UnitAddTorus
open scoped ENNReal ContDiff Topology InnerProductSpace BigOperators ComplexConjugate
open D3_QFB.EnergyPath
open O6PeriodicTestJets O6PeriodicWeakSpatial
open O2PeriodicGradientReadout O2PeriodicModalTests O2PeriodicScalarMomentum

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (d : ℕ)
local notation "M" => D3_QFB.EnergyPath.periodic d
local notation "X" => UnitAddTorus (Fin d)
local notation "V" => Vec d
local notation "K" => Fin d → ℤ

section TimeCoefficients

/-- Differentiation of the literal scalar Fourier coefficient, with
domination only by the derivative of the smooth test on a compact
neighborhood of the chosen time. -/
theorem coeff_hasDeriv (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (k : K) (t : ℝ) :
    HasDerivAt (fun r => coeff d f r k) (coeff d (jet d none f) t k) t := by
  let F (r : ℝ) (y : X) : ℂ := mFourier (-k) y * (f r y:ℂ)
  let F' (r : ℝ) (y : X) : ℂ :=
    mFourier (-k) y * (jet d none f r y:ℂ)
  have hc : Continuous (Function.uncurry f) := joint_continuous d f hf
  have hc' : Continuous (Function.uncurry (jet d none f)) :=
    joint_continuous d _ (jet_smooth d f hf none)
  have hF (r : ℝ) : Continuous (F r) :=
    (mFourier (-k)).continuous.mul
      (Complex.continuous_ofReal.comp (hc.comp (continuous_const.prodMk continuous_id)))
  have hF' (r : ℝ) : Continuous (F' r) :=
    (mFourier (-k)).continuous.mul
      (Complex.continuous_ofReal.comp (hc'.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc (t-1) (t+1))).prod
      (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn
        hc'.continuousOn
  have bound : ∀ᵐ y ∂(volume : Measure X), ∀ r ∈ Icc (t-1) (t+1),
      ‖F' r y‖ ≤ max C 0 := by
    apply ae_of_all
    intro y r hr
    rw [F',norm_mul,Complex.norm_real]
    have hchar := (mFourier (-k)).norm_coe_le_norm y
    rw [mFourier_norm] at hchar
    exact (mul_le_of_le_one_left (norm_nonneg _) hchar).trans
      ((hC (show (r,y) ∈ Icc (t-1) (t+1) ×ˢ univ from
        ⟨hr,mem_univ _⟩)).trans (le_max_left _ _))
  have hd : ∀ᵐ y ∂(volume : Measure X), ∀ r ∈ Icc (t-1) (t+1),
      HasDerivAt (fun z => F z y) (F' r y) r := by
    apply ae_of_all
    intro y r _
    have hs : ContDiff ℝ ∞ (fun z : ℝ => f z y) := by
      have hh := (hf y).comp
        (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
      simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using hh
    have H := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt
      ((hs.differentiable (by simp) r).hasDerivAt)
    exact H.const_mul (mFourier (-k) y)
  have hi : Integrable (F t) (volume : Measure X) :=
    (hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (x₀:=t) (bound:=fun _ : X => max C 0)
    (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    hi (hF' t).aestronglyMeasurable bound (integrable_const _) hd
  exact H.2

theorem coeff_dt (f : ℝ → X → ℝ) (hf : SmoothFamily d f)
    (k : K) (t : ℝ) :
    deriv (fun r => coeff d f r k) t=coeff d (jet d none f) t k :=
  (coeff_hasDeriv d f hf k t).deriv

/-- All time derivatives are obtained by repeating the same dominated
differentiation of smooth physical tests. -/
theorem coeff_smooth (f : ℝ → X → ℝ) (hf : SmoothFamily d f) (k : K) :
    ContDiff ℝ ∞ (fun t => coeff d f t k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr
      (fun t => (coeff_hasDeriv d f hf k t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (coeff_hasDeriv d f hf k t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun t => coeff d f t k)=
      (fun t => coeff d (jet d none f) t k) from funext (coeff_dt d f hf k)]
    exact ih _ (jet_smooth d f hf none)

theorem coeff_support (f : ℝ → X → ℝ)
    (hc : HasCompactSupport (Function.uncurry f)) (k : K) :
    HasCompactSupport (fun t => coeff d f t k) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport (Function.uncurry f)) from hc).image continuous_fst)
  intro t ht
  by_contra hn
  have hz : ∀ y : X, f t y=0 := by
    intro y
    apply image_eq_zero_of_notMem_tsupport
      (f:=Function.uncurry f) (x:=(t,y))
    exact fun h => hn ⟨(t,y),h,rfl⟩
  have eq : coeff d f t k=0 := by simp [coeff,scalarCoeff,mFourierCoeff,hz]
  exact ht eq

end TimeCoefficients

section Polynomial

variable (φ : ℝ → X → V) (S : Finset K)

def component (j : Fin d) : ℝ → X → ℝ := fun t y => φ t y j

def polynomial (t : ℝ) (y : X) : V :=
  WithLp.toLp 2 (fun j => (∑ k ∈ S, coeff d (component d φ j) t k * mFourier k y).re)

theorem component_smooth (hφ : weakTest M φ) (j : Fin d) :
    SmoothFamily d (component d φ j) :=
  testJet_smooth d φ hφ j none

theorem component_compact (hφ : weakTest M φ) (j : Fin d) :
    HasCompactSupport (Function.uncurry (component d φ j)) := by
  apply HasCompactSupport.of_support_subset_isCompact hφ.1
  intro z hz
  apply subset_tsupport
  intro h
  apply hz
  change φ z.1 z.2=0 at h
  simp [component,h]

theorem polynomial_smooth (hφ : weakTest M φ) :
    SmoothFamily d (polynomial d φ S) := by
  intro y
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro k _
  have char := character_smooth d (-k) y
  have c : ContDiff ℝ ∞ (fun z : V => mFourier k (M.translate y z)) := by
    simpa only [character,neg_neg] using char
  exact ((coeff_smooth d _ (component_smooth d φ hφ j) k).comp contDiff_fst).mul
    (c.comp contDiff_snd)

theorem polynomial_dt_component (hφ : weakTest M φ) (t : ℝ) (y : X)
    (j : Fin d) :
    (jet d none (polynomial d φ S) t y) j =
      (∑ k ∈ S, coeff d (testJet d φ j (some none)) t k * mFourier k y).re := by
  have h : HasDerivAt (fun r => polynomial d φ S r y)
      (jet d none (polynomial d φ S) t y) t := by
    have hs := ((polynomial_smooth d φ S hφ) y).comp
      (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
    have hs' : ContDiff ℝ ∞ (fun r => polynomial d φ S r y) := by
      simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using hs
    exact (hs'.differentiable (by simp) t).hasDerivAt
  have h₁ := (EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt h
  have H : HasDerivAt
      (fun r => ∑ k ∈ S,coeff d (component d φ j) r k * mFourier k y)
      (∑ k ∈ S,coeff d (jet d none (component d φ j)) t k * mFourier k y) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (coeff_hasDeriv d _ (component_smooth d φ hφ j) k t).mul_const _
  have eq : jet d none (component d φ j)=testJet d φ j (some none) := by
    funext r z
    have hs := (hφ.2.1 z).comp
      (contDiff_id.prodMk (contDiff_const (c:=(0:V))))
    have hs' : ContDiff ℝ ∞ (fun u => φ u z) := by
      simpa only [O3TestGeometry.origin M (O3TestGeometry.periodicCover d)] using hs
    exact ((EuclideanSpace.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      ((hs'.differentiable (by simp) r).hasDerivAt)).deriv
  rw [eq] at H
  exact h₁.unique (Complex.reCLM.hasFDerivAt.comp_hasDerivAt H)

/-- Spatial jet of the same polynomial: the actual derivative of
the positive character supplies the multiplier of the native test
derivative. -/
theorem polynomial_dx_component (hφ : weakTest M φ) (t : ℝ) (y : X)
    (i j : Fin d) :
    (jet d (some i) (polynomial d φ S) t y) j =
      (∑ k ∈ S,coeff d (testJet d φ j (some (some i))) t k * mFourier k y).re := by
  have ht := slice_test d _ (polynomial_smooth d φ S hφ) t
  change (dx M (polynomial d φ S t) i y) j = _
  rw [← component_dx d _ ht i j y]
  have H : HasDerivAt (fun r : ℝ =>
      ∑ k ∈ S,coeff d (component d φ j) t k *
        mFourier k (M.translate y (r • EuclideanSpace.single i 1)))
      (∑ k ∈ S,coeff d (component d φ j) t k *
        (sigma d i k*mFourier k y)) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    have h := character_line_deriv d (-k) i y
    have h' : HasDerivAt (fun r : ℝ => mFourier k
        (M.translate y (r • EuclideanSpace.single i 1)))
        (sigma d i k*mFourier k y) 0 := by
      change HasDerivAt (fun r : ℝ => mFourier k
        (M.translate y (r • EuclideanSpace.single i 1)))
        ((-(angular d (-k) i : ℂ)*Complex.I)*mFourier k y) 0 at h
      convert h using 1 <;> simp [sigma,angular,Int.cast_neg] <;> ring
    exact h'.const_mul _
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt H).deriv
  change deriv (fun r : ℝ =>
    (∑ k ∈ S,coeff d (component d φ j) t k *
      mFourier k (M.translate y (r • EuclideanSpace.single i 1))).re) 0 = _
  rw [hd]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have he : testJet d φ j (some (some i)) t =
      dx M (component d φ j t) i := by
    funext z
    exact (component_dx d (φ t) (slice_test d φ hφ.2.1 t) i j z).symm
  unfold coeff
  rw [he,scalarCoeff_dx d _ (slice_test d _ (component_smooth d φ hφ j) t) i k]
  ring

/-- All jets of the literal common polynomial, rather than a family
of unrelated approximations of the individual derivatives. -/
theorem polynomial_jet_component (hφ : weakTest M φ) (t : ℝ) (y : X)
    (j : Fin d) (i : Option (Option (Fin d))) :
    testJet d (polynomial d φ S) j i t y =
      (∑ k ∈ S,coeff d (testJet d φ j i) t k * mFourier k y).re := by
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | none => exact polynomial_dt_component d φ S hφ t y j
    | some i => exact polynomial_dx_component d φ S hφ t y i j

end Polynomial

section Transverse

variable (φ : ℝ → X → V)

/-- The literal Fourier coefficients of each test slice satisfy
the same physical angular transversality as the separated tests. -/
theorem coefficient_transverse (hφ : weakTest M φ) (t : ℝ) (k : K) :
    ∑ j : Fin d, (angular d k j:ℂ)*coeff d (component d φ j) t k=0 := by
  classical
  have h (j : Fin d) :
      sigma d j k*coeff d (component d φ j) t k =
        scalarCoeff d (fun y => (dx M (φ t) j y) j) k := by
    rw [← scalarCoeff_dx d _ (slice_test d _ (component_smooth d φ hφ j) t) j k]
    congr 1
    funext y
    exact component_dx d (φ t) (slice_test d φ hφ.2.1 t) j j y
  have sum0 : ∑ j : Fin d,sigma d j k*coeff d (component d φ j) t k=0 := by
    simp_rw [h,scalarCoeff,mFourierCoeff]
    rw [← integral_finsetSum Finset.univ]
    · apply integral_eq_zero_of_ae
      apply ae_of_all
      intro y
      simp only [smul_eq_mul,← Finset.mul_sum,← Complex.ofReal_sum,hφ.2.2 t y,
        Complex.ofReal_zero,mul_zero]
    · intro j _
      have hc : Continuous (fun y : X => (dx M (φ t) j y) j) :=
        (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous.comp
          (dx_continuous d (φ t) (slice_test d φ hφ.2.1 t) j)
      exact ((mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp hc))
        .integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : Complex.I*(∑ j : Fin d,
      (angular d k j:ℂ)*coeff d (component d φ j) t k)=0 := by
    rw [Finset.mul_sum]
    convert sum0 using 1
    apply Finset.sum_congr rfl
    intro j _
    unfold sigma angular
    ring
  exact (mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero

def amplitude (k : K) (real : Bool) (t : ℝ) : V :=
  WithLp.toLp 2 (fun j => part real (coeff d (component d φ j) t k))

theorem amplitude_transverse (hφ : weakTest M φ) (t : ℝ) (k : K) (real : Bool) :
    ∑ j : Fin d,angular d k j*amplitude d φ k real t j=0 := by
  have h := coefficient_transverse d φ hφ t k
  cases real
  · have H := congrArg Complex.im h
    simpa [amplitude,part,Complex.im_sum,Complex.mul_im] using H
  · have H := congrArg Complex.re h
    simpa [amplitude,part,Complex.re_sum,Complex.mul_re] using H

/-- A fixed real orthogonal projection, defined even at k=0. -/
def transverseProjection (k : K) : V →L[ℝ] V :=
  (ℝ ∙ O2PeriodicConvectionReadout.realWave d k)ᗮ.starProjection

def transverseBasis (k : K) (j : Fin d) : V :=
  transverseProjection d k (EuclideanSpace.single j 1)

theorem transverseBasis_valid (k : K) (j : Fin d) :
    ∑ i : Fin d,angular d k i*transverseBasis d k j i=0 := by
  have H := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((ℝ ∙ O2PeriodicConvectionReadout.realWave d k)ᗮ.starProjection_apply_mem
      (EuclideanSpace.single j 1))
  simpa only [O2PeriodicConvectionReadout.realWave,angular_inner] using H

theorem transverse_decompose (k : K) (v : V)
    (hv : ∑ j : Fin d,angular d k j*v j=0) :
    (∑ j : Fin d,v j • transverseBasis d k j)=v := by
  have hmem : v ∈ (ℝ ∙ O2PeriodicConvectionReadout.realWave d k)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    exact (angular_inner d k v).trans hv
  have fixed : transverseProjection d k v=v :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have sum : (∑ j : Fin d,v j • EuclideanSpace.single j 1)=v := by
    apply PiLp.ext
    intro i
    simp [PiLp.sum_apply,PiLp.smul_apply,EuclideanSpace.single_apply]
  unfold transverseBasis
  simp_rw [← map_smul]
  rw [← map_sum,sum,fixed]

def eta (k : K) (real : Bool) (j : Fin d) (t : ℝ) : ℝ :=
  part real (coeff d (component d φ j) t k)

theorem eta_smooth (hφ : weakTest M φ) (k : K) (real : Bool) (j : Fin d) :
    ContDiff ℝ ∞ (eta d φ k real j) := by
  cases real
  · exact Complex.imCLM.contDiff.comp (coeff_smooth d _ (component_smooth d φ hφ j) k)
  · exact Complex.reCLM.contDiff.comp (coeff_smooth d _ (component_smooth d φ hφ j) k)

theorem eta_compact (hφ : weakTest M φ) (k : K) (real : Bool) (j : Fin d) :
    HasCompactSupport (eta d φ k real j) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (coeff_support d _ (component_compact d φ hφ j) k)
  intro t ht
  apply subset_tsupport
  intro h
  apply ht
  cases real <;> simp [eta,part,show coeff d (component d φ j) t k=0 from h]

/-- Same polynomial as a finite sum of genuine transverse separated
Fourier tests. The negative character convention of the O2 readout
gives PLUS the imaginary amplitude times its imaginary phase. -/
theorem polynomial_separated (hφ : weakTest M φ) (S : Finset K)
    (t : ℝ) (y : X) :
    polynomial d φ S t y =
      ∑ k ∈ S, ∑ real : Bool, ∑ j : Fin d,
        separatedTest d k (transverseBasis d k j) real (eta d φ k real j) t y := by
  classical
  have each (k : K) (real : Bool) :
      (∑ j : Fin d,separatedTest d k (transverseBasis d k j) real
        (eta d φ k real j) t y) =
      phase d k real y • amplitude d φ k real t := by
    unfold separatedTest
    simp_rw [smul_comm (eta d φ k real _ t) (phase d k real y),
      ← Finset.smul_sum]
    congr 1
    exact transverse_decompose d k _ (amplitude_transverse d φ hφ t k real)
  simp_rw [each]
  apply PiLp.ext
  intro j
  simp only [polynomial,PiLp.toLp_apply,PiLp.sum_apply,PiLp.smul_apply,smul_eq_mul,
    Complex.re_sum,Finset.sum_bool]
  apply Finset.sum_congr rfl
  intro k _
  simp [phase,part,amplitude,character,mFourier_neg,Complex.mul_re] <;> ring

/-- A native weak test whose three kinds of jets are simultaneously
close to the original test, with an exact finite separated
representation (valid also when the mean test does not vanish). -/
theorem polynomial_separated_approx (hφ : weakTest M φ) (T ε : ℝ) (he : 0<ε) :
    ∃ S : Finset K,
      (∀ k ∈ S,∀ real j,
        weakTest M (separatedTest d k (transverseBasis d k j) real
          (eta d φ k real j))) ∧
      (∀ t y, polynomial d φ S t y =
        ∑ k ∈ S,∑ real : Bool,∑ j : Fin d,
          separatedTest d k (transverseBasis d k j) real (eta d φ k real j) t y) ∧
      ∀ j i t, t∈Icc 0 T → ∀ y : X,
        |testJet d (polynomial d φ S) j i t y-testJet d φ j i t y|≤ε := by
  obtain ⟨S,hS⟩ := native_test_jet_exhaustion d φ hφ T ε he
  refine ⟨S,?_,polynomial_separated d φ hφ S,?_⟩
  · intro k hk real j
    exact separatedTest_valid d k (transverseBasis d k j)
      (transverseBasis_valid d k j) real (eta d φ k real j)
      (eta_smooth d φ hφ k real j) (eta_compact d φ hφ k real j)
  · intro j i t ht y
    rw [polynomial_jet_component d φ S hφ t y j i]
    have H := Complex.abs_re_le_norm
      ((∑ k ∈ S,coeff d (testJet d φ j i) t k • mFourier k y)-
        (testJet d φ j i t y:ℂ))
    exact (by simpa only [Complex.sub_re,Complex.ofReal_re,smul_eq_mul] using H :
      |(∑ k ∈ S,coeff d (testJet d φ j i) t k * mFourier k y).re-
        testJet d φ j i t y| ≤
        ‖(∑ k ∈ S,coeff d (testJet d φ j i) t k • mFourier k y)-
          (testJet d φ j i t y:ℂ)‖).trans (hS S Subset.rfl j i t ht y)

end Transverse

#check @coeff_hasDeriv
#check @coeff_smooth
#check @polynomial_jet_component
#check @coefficient_transverse
#check @polynomial_separated
#check @polynomial_separated_approx

end
end AttackOnStokes.Bridges.O6PeriodicTestPolynomial
