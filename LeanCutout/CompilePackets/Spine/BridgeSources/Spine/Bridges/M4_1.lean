import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic
import Spine.Bridges.M4_1T
import Spine.Bridges.M4_1R

/-! # M4.1 · GGH_NATIVE_STOKES_HILBERT

Scope. Fix ν,T>0, s=n/2−1 and real solenoidal data (a,f) in H^s × L²_t H^(s−1). Use the physical
multiplier λ of −Δ. Start with smooth Fourier cutoffs and smooth time forcing. The scalar source
requires a differentiable primitive.

Registered identity. S_ν:X_T^s → H^s_σ⊕L²_tH^(s−1)_σ is onto, and
‖u‖²_G=‖u(0)‖²_s+ν⁻¹‖u′+νAu‖²_(L²H^(s−1)).

Proof status in the dossier. Derived on the registered inputs. The result is isometric for the
pullback metric. The frozen intersection metric only inherits bounded isomorphism;
metric-dependent adjoints and Gram constants need calibration.

Dossier: endpoints/subspines/M4.1.md
-/

namespace AttackOnStokes.Bridges.M4_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  nu : ℝ
  coords : X → A × F
  solve : A → F → X
  graphSq : X → ℝ
  dataSq : A → ℝ
  forceSq : F → ℝ
  nativeNorm : X → ℝ
  safeNorm : X → ℝ

variable {A F X : Type*} (ctx : Context A F X)

/-- Stokes initial data and forcing determine every native trajectory on each finite physical
horizon. Inputs: periodicGalerkinRhs, fourierIntegralInv_heatGaussian. -/
def step1 : Prop :=
  (∀ a f, ctx.coords (ctx.solve a f) = (a, f)) ∧ (∀ u, ctx.solve (ctx.coords u).1 (ctx.coords u).2 =
    u)

/-- The graph is a Hilbert space in the pulled-back weighted metric and carries the usual
intersection topology. Inputs: S1, criticalSobolevRepr, CRITICAL_HHALF_STRONG_TRACE. -/
def step2 : Prop :=
  ∀ a f, ctx.graphSq (ctx.solve a f) = ctx.dataSq a + ctx.forceSq f / ctx.nu

/-- The result also gives a bounded isomorphism in the frozen safe-order metric. Inputs: S2. -/
def step3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u, ctx.nativeNorm u ≤ C * ctx.safeNorm u ∧ ctx.safeNorm u ≤ C * ctx.nativeNorm
    u

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_1

namespace AttackOnStokes.Bridges.M4_1

open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {A F X : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On the physical intersection space these are the trace, weak time
derivative and positive spatial Laplacian. The operator reads the actual
unweighted initial and forcing coordinates of each trajectory. -/
def physicalCoords (ν : ℝ) (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F) : X →L[ℝ] A × F :=
  tr.prod (dt + ν • lap)

def weightedCoords (ν : ℝ) (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F) :
    X →L[ℝ] WithLp 2 (A × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A F).symm.toContinuousLinearMap.comp
    (tr.prod ((Real.sqrt ν)⁻¹ • (dt + ν • lap)))

/-- Endow the realized Stokes graph with the pullback of a complete
Hilbert direct sum. The frozen norm is the original intersection norm. -/
def nativeCoordinateContext (ν : ℝ) (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F)
    (solve : A → F → X) : Context A F X where
  nu := ν
  coords := physicalCoords ν tr dt lap
  solve := solve
  graphSq u := ‖weightedCoords ν tr dt lap u‖ ^ 2
  dataSq a := ‖a‖ ^ 2
  forceSq f := ‖f‖ ^ 2
  nativeNorm u := ‖weightedCoords ν tr dt lap u‖
  safeNorm u := ‖u‖

/-- Assemble the registered domain inverse in its physical coordinates.
The bounded inverse theorem here proves the two metric comparisons in the
original trajectory space, without taking comparison constants as inputs. -/
theorem calibratedStokesAssembly {ν : ℝ} (hν : 0 < ν)
    (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F) (solve : A → F → X)
    (right : ∀ a f, physicalCoords ν tr dt lap (solve a f) = (a,f))
    (left : ∀ u, solve (physicalCoords ν tr dt lap u).1 (physicalCoords ν tr dt lap u).2 = u) :
    conclusion (nativeCoordinateContext ν tr dt lap solve) ∧
      ∃ S : X ≃L[ℝ] WithLp 2 (A × F), ∀ u, S u = weightedCoords ν tr dt lap u := by
  let W := weightedCoords ν tr dt lap
  have coords (a f) : tr (solve a f) = a ∧ dt (solve a f) + ν • lap (solve a f) = f :=
    ⟨congrArg Prod.fst (right a f),congrArg Prod.snd (right a f)⟩
  have hroot := Real.sqrt_pos.mpr hν
  have repr (x : X) : (W x).ofLp = (tr x,(Real.sqrt ν)⁻¹ • (dt x + ν • lap x)) := rfl
  have winj : Function.Injective W := by
    intro u v huv
    have h := congrArg WithLp.ofLp huv
    rw [repr,repr] at h
    obtain ⟨htr,hf⟩ := Prod.ext_iff.mp h
    change tr u = tr v at htr
    have hf' : dt u + ν • lap u = dt v + ν • lap v := (smul_right_injective _ (inv_ne_zero hroot.ne')) hf
    calc
      u = solve (tr u) (dt u + ν • lap u) := (left _).symm
      _ = solve (tr v) (dt v + ν • lap v) := by rw [htr,hf']
      _ = v := left _
  have won : Function.Surjective W := by
    intro y
    let x := solve y.fst ((Real.sqrt ν) • y.snd)
    refine ⟨x,?_⟩
    apply WithLp.ofLp_injective
    rw [repr]
    have h := coords y.fst ((Real.sqrt ν) • y.snd)
    change (tr x,(Real.sqrt ν)⁻¹ • (dt x + ν • lap x)) = y.ofLp
    rw [show tr x = _ from h.1,show dt x + ν • lap x = _ from h.2,inv_smul_smul₀ hroot.ne']
    rfl
  let S := ContinuousLinearEquiv.ofBijective W (LinearMap.ker_eq_bot.mpr winj) (LinearMap.range_eq_top.mpr won)
  have Se (u : X) : S u = W u := rfl
  have g (a f) : ‖W (solve a f)‖ ^ 2 = ‖a‖ ^ 2 + ‖f‖ ^ 2 / ν := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖tr (solve a f)‖^2 + ‖(Real.sqrt ν)⁻¹ • (dt (solve a f) + ν • lap (solve a f))‖^2 = _
    rw [(coords a f).1,(coords a f).2,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hroot.le),
      mul_pow,inv_pow,Real.sq_sqrt hν.le,div_eq_inv_mul]
  let C := max 1 (max ‖W‖ ‖(S.symm : WithLp 2 (A × F) →L[ℝ] X)‖)
  have fw : ‖W‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have bw : ‖(S.symm : WithLp 2 (A × F) →L[ℝ] X)‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨⟨right,left⟩,g,C,zero_lt_one.trans_le (le_max_left _ _),?_⟩,S,Se⟩
  intro u
  refine ⟨(W.le_opNorm _).trans (mul_le_mul_of_nonneg_right fw (norm_nonneg _)),?_⟩
  calc
    ‖u‖ = ‖S.symm (S u)‖ := by rw [S.symm_apply_apply]
    _ ≤ _ := ((S.symm : WithLp 2 (A × F) →L[ℝ] X).le_opNorm _).trans (mul_le_mul_of_nonneg_right bw (norm_nonneg _))

/-- Use the periodic domain solver on the very same trace and residual
coordinates as its native graph. -/
theorem periodicStokesAssembly (c : M4_1T.Context A F X) (hν : 0 < c.nu)
    (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F)
    (coordinateCalibration : c.coords = physicalCoords c.nu tr dt lap) (domain : M4_1T.step2 c) :
    conclusion (nativeCoordinateContext c.nu tr dt lap c.solve) ∧
      ∃ S : X ≃L[ℝ] WithLp 2 (A × F), ∀ u, S u = weightedCoords c.nu tr dt lap u := by
  obtain ⟨⟨hr,hl⟩,_⟩ := domain
  rw [coordinateCalibration] at hr hl
  exact calibratedStokesAssembly hν tr dt lap c.solve hr hl

/-- The nonperiodic domain solver carries its unshifted, inhomogeneous
physical coordinates into the same metric assembly. -/
theorem euclideanStokesAssembly (c : M4_1R.Context A F X) (hν : 0 < c.nu)
    (tr : X →L[ℝ] A) (dt lap : X →L[ℝ] F)
    (coordinateCalibration : c.coords = physicalCoords c.nu tr dt lap) (domain : M4_1R.step2 c) :
    conclusion (nativeCoordinateContext c.nu tr dt lap c.solve) ∧
      ∃ S : X ≃L[ℝ] WithLp 2 (A × F), ∀ u, S u = weightedCoords c.nu tr dt lap u := by
  obtain ⟨hr,hl⟩ := domain
  rw [coordinateCalibration] at hr hl
  exact calibratedStokesAssembly hν tr dt lap c.solve hr hl

section WeakEquation

variable {B D : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]

abbrev timeForce (B : Type*) [NormedAddCommGroup B] (T : ℝ) :=
  Lp B 2 (volume.restrict (Ioc 0 T))

/-- Physical Fourier frequencies are cycles per spatial unit. The same
formula applies to counting measure on the dual lattice and Lebesgue
measure on Euclidean frequencies, component by component. -/
def laplaceForm {Ξ : Type*} [MeasurableSpace Ξ] (m : Measure Ξ) {n : ℕ}
    (ξ : Ξ → EuclideanSpace ℝ (Fin n)) (v test : Ξ → EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∫ k, (4 * Real.pi ^ 2 * ‖ξ k‖ ^ 2) * (inner ℂ (test k) (v k)).re ∂m

omit [CompleteSpace A] [CompleteSpace X] [CompleteSpace B] [CompleteSpace D] in
/-- Identify the domain construction's linear coordinate maps on its
actual continuous mild path. The differential test identities here apply
to every member of the ambient intersection space, without imposing a
Stokes equation, and retain the positive Fourier Laplacian normalization. -/
theorem weakStokesWithPhysicalSymbol {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}
    (T : ℝ) (ν : ℝ) (m : Measure Ξ) (ξ : Ξ → EuclideanSpace ℝ (Fin n))
    (trace : X →L[ℝ] A) (dt lap : X →L[ℝ] timeForce B T)
    (solution : A → timeForce B T → X)
    (right : ∀ a f, physicalCoords ν trace dt lap (solution a f) = (a,f))
    (path : X → ℝ → A) (traceAt : ∀ u, trace u = path u 0)
    (continuousPath : ∀ u, ContinuousOn (path u) (Icc 0 T))
    (high : X → timeForce D T) (embedHigh : D →L[ℝ] A)
    (highPath : ∀ u, ∀ᵐ t ∂volume.restrict (Ioc 0 T), embedHigh (high u t) = path u t)
    (hat : A → Ξ → EuclideanSpace ℂ (Fin n)) {J : Type*}
    (test : J → Ξ → EuclideanSpace ℂ (Fin n)) (weakSpace : J → B →L[ℝ] ℝ)
    (statePair : J → A →L[ℝ] ℝ)
    (lapRule : ∀ u j, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      weakSpace j (lap u t) = laplaceForm m ξ (hat (path u t)) (test j))
    (dtRule : ∀ u j (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in Ioc 0 T, φ t * weakSpace j (dt u t)) =
        -(∫ t in Ioc 0 T, deriv φ t * statePair j (path u t))) (a : A) (f : timeForce B T) :
    let u := solution a f
    path u 0 = a ∧ ContinuousOn (path u) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), embedHigh (high u t) = path u t) ∧
      dt u + ν • lap u = f ∧
      ∀ j (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        (∫ t in Ioc 0 T, φ t * (weakSpace j (f t) - ν * laplaceForm m ξ (hat (path u t)) (test j))) =
        -(∫ t in Ioc 0 T, deriv φ t * statePair j (path u t)) := by
  let u := solution a f
  have tr : trace u = a := congrArg Prod.fst (right a f)
  have he : dt u + ν • lap u = f := congrArg Prod.snd (right a f)
  refine ⟨(traceAt u).symm.trans tr,continuousPath u,highPath u,he,?_⟩
  intro j φ hs hc hsup
  rw [← dtRule u j φ hs hc hsup]
  apply integral_congr_ae
  have he' : (fun t => dt u t + ν • lap u t) =ᵐ[volume.restrict (Ioc 0 T)] f := by
    refine .trans ?_ (Filter.EventuallyEq.of_eq (congrArg (fun z : timeForce B T => (z : ℝ → B)) he))
    exact ((Lp.coeFn_add (dt u) (ν • lap u)).trans ((Filter.EventuallyEq.rfl).add (Lp.coeFn_smul ν (lap u)))).symm
  filter_upwards [he',lapRule u j] with t hf hLap
  rw [← hf,map_add,map_smul,hLap,smul_eq_mul,add_sub_cancel_right]

end WeakEquation
end
end AttackOnStokes.Bridges.M4_1

#print axioms AttackOnStokes.Bridges.M4_1.calibratedStokesAssembly
#print axioms AttackOnStokes.Bridges.M4_1.weakStokesWithPhysicalSymbol
