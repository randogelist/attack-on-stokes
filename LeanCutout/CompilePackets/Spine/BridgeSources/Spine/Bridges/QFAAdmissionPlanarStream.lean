import Spine.Bridges.QFAAdmissionPlanar
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # O1/M2: compact stream-function momentum tests

In the plane use curl of a scalar stream function, not a componentwise
cutoff of a solenoidal vector field. The latter destroys divergence zero.
The scalar stream domain is the actual real Schwartz space on spacetime;
the map uses only the two spatial derivatives. Compact scalar streams
produce the literal compact solenoidal tests of DimensionalEnergyPath.
Density of compact scalar streams comes from QFALC005.Density, the
retained arbitrary-dimensional Schwartz cutoff proof.

This module prepares the spatial/test-class portion of the planar
momentum bridge. Continuity of the native weak-momentum functional on
the stream image, band-limited dual-test realization, and the uniform
Bernstein estimate are still to be supplied. The receiving lemma keeps
continuity explicit. No physical LowBandControl or A-tier pass is claimed.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionPlanarStream

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace SchwartzMap LineDeriv
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

abbrev Plane := Vec 2
abbrev Z := ℝ × Plane
abbrev Scalar := 𝓢(Z, ℝ)
abbrev Vector := 𝓢(Z, Plane)

def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

def spatial (i : Fin 2) : Z := (0, e i)

/-- A directional derivative on the actual spacetime Schwartz space. -/
def D (i : Fin 2) : Scalar →L[ℝ] Scalar :=
  lineDerivOpCLM ℝ Scalar (spatial i)

/-- The stream map is continuous for the full Schwartz topology. -/
def stream : Scalar →L[ℝ] Vector :=
  (SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (e 0))).comp (D 1) -
  (SchwartzMap.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (e 1))).comp (D 0)

theorem stream_apply (ψ : Scalar) (z : Z) :
    stream ψ z =
      fderiv ℝ ψ z (spatial 1) • e 0 -
      fderiv ℝ ψ z (spatial 0) • e 1 := by
  rfl

/-- Chain rule along one of the two literal spatial lines in the weak-test
definition. Time is held fixed, not differentiated. -/
private theorem dx_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Z → F) (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Plane) (i : Fin 2) :
    dx (euclidean 2) (fun y => f (t,y)) i x =
      fderiv ℝ f (t,x) (spatial i) := by
  let z : Z := (t,x)
  let v : Z := spatial i
  have hl : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    have hc : HasDerivAt (fun _ : ℝ => z) 0 0 := hasDerivAt_const _ _
    simpa only [Pi.add_apply, zero_add, one_smul] using
      hc.add ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hd : HasDerivAt (fun s : ℝ => f (z + s • v))
      (fderiv ℝ f z v) 0 := by
    have h := (hf.differentiable (by simp) (z + (0:ℝ) • v)).hasFDerivAt
    simpa only [zero_smul, add_zero, Function.comp_apply] using h.comp_hasDerivAt hl
  have eq : (fun s : ℝ => f (t, (euclidean 2).translate x
      (s • EuclideanSpace.single i 1))) = fun s : ℝ => f (z+s • v) := by
    funext s
    congr 1
    change (t, x + s • e i) = (t,x) + s • (0,e i)
    simp
  unfold dx
  rw [eq]
  exact hd.deriv

/-- The spatial derivative of the curl stream is the corresponding
second derivative of the scalar stream. -/
private theorem stream_derivative (ψ : Scalar) (z : Z) (v : Z) :
    fderiv ℝ (stream ψ : Z → Plane) z v =
      (fderiv ℝ (fderiv ℝ (ψ : Z → ℝ)) z v) (spatial 1) • e 0 -
      (fderiv ℝ (fderiv ℝ (ψ : Z → ℝ)) z v) (spatial 0) • e 1 := by
  let E := Z →L[ℝ] ℝ
  let A : E →L[ℝ] Plane :=
    (ContinuousLinearMap.toSpanSingleton ℝ (e 0)).comp
      (ContinuousLinearMap.apply ℝ ℝ (spatial 1)) -
    (ContinuousLinearMap.toSpanSingleton ℝ (e 1)).comp
      (ContinuousLinearMap.apply ℝ ℝ (spatial 0))
  have hs : (stream ψ : Z → Plane) = fun w => A (fderiv ℝ (ψ : Z → ℝ) w) := by
    funext w
    rw [stream_apply]
    rfl
  have hd : Differentiable ℝ (fderiv ℝ (ψ : Z → ℝ)) :=
    ((ψ.smooth ⊤).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have h := (A.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
  rw [hs]
  exact congrArg (fun L : Z →L[ℝ] Plane => L v) h

/-- The two mixed spatial derivatives cancel exactly, with no PDE or
divergence hypothesis on the scalar potential. -/
theorem stream_solenoidal (ψ : Scalar) (t : ℝ) (x : Plane) :
    (∑ i : Fin 2, dx (euclidean 2)
      (fun y => stream ψ (t,y)) i x i) = 0 := by
  rw [Fin.sum_univ_two,
    dx_slice (stream ψ) ((stream ψ).smooth ⊤) t x 0,
    dx_slice (stream ψ) ((stream ψ).smooth ⊤) t x 1,
    stream_derivative, stream_derivative]
  have hs : IsSymmSndFDerivAt ℝ (ψ : Z → ℝ) (t,x) :=
    (ψ.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by simp)
  have h := hs (spatial 0) (spatial 1)
  simp [e, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, h]

/-- Compact scalar streams produce compact vector streams. Derivatives
and multiplication by fixed vectors do not enlarge support. -/
theorem stream_tsupport (ψ : Scalar) :
    tsupport (stream ψ : Z → Plane) ⊆ tsupport (ψ : Z → ℝ) := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra hz0
  have h0 : D 0 ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hm => hz0 (SchwartzMap.tsupport_lineDerivOp_subset (spatial 0) ψ hm))
  have h1 : D 1 ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun hm => hz0 (SchwartzMap.tsupport_lineDerivOp_subset (spatial 1) ψ hm))
  apply hz
  change (D 1 ψ z • e 0 - D 0 ψ z • e 1) = 0
  simp [h0,h1]

theorem stream_compact (ψ : Scalar) (hψ : HasCompactSupport (ψ : Z → ℝ)) :
    HasCompactSupport (stream ψ : Z → Plane) :=
  hψ.of_isClosed_subset isClosed_closure (stream_tsupport ψ)

/-- Literal native weak momentum tests obtained from compact streams. -/
theorem stream_weakTest (ψ : Scalar) (hψ : HasCompactSupport (ψ : Z → ℝ)) :
    weakTest (euclidean 2) (fun t x => stream ψ (t,x)) := by
  refine ⟨?_, ?_, stream_solenoidal ψ⟩
  · exact stream_compact ψ hψ
  · intro x
    change ContDiff ℝ ∞ (fun z : Z => stream ψ (z.1, x+z.2))
    exact ((stream ψ).smooth ⊤).comp
      (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

/-- The compact stream images are dense in the image of the full
Schwartz stream map, for the full vector Schwartz topology. -/
theorem stream_mem_closure_compact (ψ : Scalar) :
    stream ψ ∈ closure (stream '' {φ : Scalar | HasCompactSupport (φ : Z → ℝ)}) := by
  let C : Set Scalar := {φ | HasCompactSupport (φ : Z → ℝ)}
  have hd : Dense C := SchwartzMap.qfa_dense_hasCompactSupport
  apply stream.continuous.image_closure_subset_closure_image
  exact ⟨ψ, hd ψ, rfl⟩

/-- Continuous scalar residuals annihilating the compact stream images
annihilate all Schwartz streams. This is a receiving lemma for the
physical momentum functional, whose continuity is an independent step. -/
theorem residual_zero_on_stream (R : Vector → ℝ) (hR : Continuous R)
    (compactZero : ∀ ψ : Scalar, HasCompactSupport (ψ : Z → ℝ) → R (stream ψ) = 0)
    (ψ : Scalar) : R (stream ψ) = 0 := by
  have hc : IsClosed {v : Vector | R v = 0} :=
    isClosed_eq hR continuous_const
  have sub : stream '' {φ : Scalar | HasCompactSupport (φ : Z → ℝ)} ⊆
      {v : Vector | R v = 0} := by
    rintro v ⟨φ,hφ,rfl⟩
    exact compactZero φ hφ
  exact hc.closure_subset sub (stream_mem_closure_compact ψ)


/-- The actual weak-equation residual on a vector Schwartz test. Its
initial term, nonlinear contraction, and original weak gradient are
unchanged from DimensionalEnergyPath. -/
def nativeResidual {ν : ℝ} {a : Field (euclidean 2)}
    (p : LHPath (euclidean 2) ν a) (v : Vector) : ℝ :=
  let φ : ℝ → Plane → Plane := fun t x => v (t,x)
  (∫ t in Ici (0:ℝ), ∫ x : Plane,
      ⟪p.2.raw t x, deriv (fun s => φ s x) t⟫_ℝ +
      (∑ i : Fin 2, p.2.raw t x i *
        ⟪p.2.raw t x, dx (euclidean 2) (φ t) i x⟫_ℝ) -
      ν * (∑ i : Fin 2, ⟪p.2.grad t i x, dx (euclidean 2) (φ t) i x⟫_ℝ)) +
    (∫ x : Plane, ⟪a x, φ 0 x⟫_ℝ)

theorem nativeResidual_compactZero {ν : ℝ} {a : Field (euclidean 2)}
    (p : LHPath (euclidean 2) ν a) (ψ : Scalar)
    (hψ : HasCompactSupport (ψ : Z → ℝ)) :
    nativeResidual p (stream ψ) = 0 :=
  p.2.equation (fun t x => stream ψ (t,x)) (stream_weakTest ψ hψ)

/-- This removes the compact-support restriction once genuine continuity
of the native residual has been proved. That continuity is not assumed
by the original weak-solution contract and remains to be constructed. -/
theorem nativeResidual_stream_of_continuous {ν : ℝ} {a : Field (euclidean 2)}
    (p : LHPath (euclidean 2) ν a) (h : Continuous (nativeResidual p))
    (ψ : Scalar) : nativeResidual p (stream ψ) = 0 :=
  residual_zero_on_stream (nativeResidual p) h
    (fun q hq => nativeResidual_compactZero p q hq) ψ

#check @nativeResidual_compactZero
#check @nativeResidual_stream_of_continuous
#check @stream_solenoidal
#check @stream_weakTest
#check @stream_mem_closure_compact
#check @residual_zero_on_stream

end
end AttackOnStokes.Bridges.QFAAdmissionPlanarStream
