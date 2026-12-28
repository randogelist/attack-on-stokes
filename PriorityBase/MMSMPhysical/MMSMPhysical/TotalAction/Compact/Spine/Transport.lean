import MMSMPhysical.TotalAction.Compact.Spine.Grids
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! BX44, BX47. The same trilinear identity controls the force on
arbitrary fields and all dyadic interactions on restricted fields. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false
open BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ContDiff

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
open Native CXCore
namespace Fixed

def form : ∀ i : MMSM.Case, H i → H i → H i → ℝ
  | (d,.torus), f,g,h =>
    ∫ z, (lattice d.val).triad f g h z ∂(lattice d.val).σ.prod (lattice d.val).σ
  | (d,.wholeSpace), f,g,h =>
    ∫ z, (continuum d.val).triad f g h z ∂(continuum d.val).σ.prod (continuum d.val).σ

theorem continuum_wave (d : ℕ) : Measurable (continuum d).wave := by
  have he : Continuous (fun x : Euclidean.Space d => fun j => (x j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).comp he).measurable

def Representation (i : MMSM.Case) : Prop :=
  ∀ f g : H i, ∃ u : H i, ∀ h : H i, ⟪h,u⟫ = form i f g h

theorem Representation.exists_product {i : MMSM.Case} (hr : Representation i) :
    ∃ B, Pairing i B := by
  rcases i with ⟨d,r⟩
  cases r with
  | torus =>
    letI := lattice_sfinite d.val
    exact (lattice_grid d.val).realize (measurable_of_countable _) hr
  | wholeSpace =>
    letI := continuum_sfinite d.val
    exact (continuum_grid d.val).realize (continuum_wave d.val) hr

/-- Representation is pointwise in the two input fields. It contains
no operator or linearity witness. -/
structure Transport (i : MMSM.Case) where
  rep : Representation i
  test : Set (H i)
  core : TestCore test

def Transport.of_torus (j : MMSM.Case) (rep : Representation (j.1,.torus))
    (S : Set (T j.1.val))
    (cuts : ∀ f : T j.1.val, ∀ n : ℝ, 1 ≤ n → f - (lattice j.1.val).calculus.high n f ∈ S) :
    Transport (j.1,.torus) :=
  ⟨rep,S,TestCore.of_torus (lattice j.1.val).calculus cuts⟩

def Transport.of_whole (j : MMSM.Case) (rep : Representation (j.1,.wholeSpace))
    (S : Set (W j.1.val)) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : W j.1.val →ₗᵢ[ℝ] V) (c : ℝ) (hc : 0 ≤ c)
    (cuts : ∀ f : W j.1.val, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ n : ℝ, 1 ≤ n → ∃ φ ∈ S, ∃ (χ : V →L[ℝ] V) (w : V) (q : ℝ),
        e φ = χ (e ((continuum j.1.val).calculus.high (1 / n) f)) + w ∧
        (∀ v, ‖χ v‖ ≤ ‖v‖) ∧
        ‖e f - χ (e f)‖ ^ 2 ≤ radialMass μ (Ioi (n ^ 2)) ∧
        q ≤ 2 * n * ‖f‖ ∧ ‖w‖ ≤ (c / n ^ 2) * q) :
    Transport (j.1,.wholeSpace) :=
  ⟨rep,S,TestCore.of_whole (continuum j.1.val).calculus e c hc
    (continuum_grid j.1.val).toGeometry.energy_pos cuts⟩

variable {i : MMSM.Case} (b : Transport i)

def Transport.B : Product i := b.rep.exists_product.choose

theorem Transport.law : Pairing i b.B := b.rep.exists_product.choose_spec

theorem Transport.read (f g h : H i) : ⟪h,b.B f g⟫ = form i f g h := by
  rcases i with ⟨d,r⟩
  cases r with
  | torus =>
    have hl : (lattice d.val).TransportLaw b.B := b.law
    exact hl f g h
  | wholeSpace =>
    have hl : (continuum d.val).TransportLaw b.B := b.law
    exact hl f g h

theorem Transport.unique (c : Transport i) (f g : H i) : b.B f g = c.B f g := by
  have he : ⟪b.B f g - c.B f g,b.B f g - c.B f g⟫ = 0 := by
    rw [inner_sub_right,b.read f g,c.read f g,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

theorem lattice_add (d : ℕ) (x y : Mode d) :
    (lattice d).wave (x+y) = (lattice d).wave x + (lattice d).wave y := by
  apply PiLp.ext
  intro j
  change (((2 * Real.pi) * ((x j + y j : ℤ) : ℝ) : ℝ) : ℂ) =
    (((2 * Real.pi) * (x j : ℝ) : ℝ) : ℂ) + (((2 * Real.pi) * (y j : ℝ) : ℝ) : ℂ)
  rw [Int.cast_add,mul_add,Complex.ofReal_add]

theorem continuum_add (d : ℕ) (x y : Euclidean.Space d) :
    (continuum d).wave (x+y) = (continuum d).wave x + (continuum d).wave y := by
  apply PiLp.ext
  intro j
  exact Complex.ofReal_add (x j) (y j)

theorem lattice_neg (d : ℕ) :
    MeasurePreserving (fun x : Mode d => -x) (lattice d).σ (lattice d).σ :=
  Measure.measurePreserving_neg (Measure.count : Measure (Mode d))

theorem continuum_neg (d : ℕ) :
    MeasurePreserving (fun x : Euclidean.Space d => -x) (continuum d).σ (continuum d).σ := by
  let c := ENNReal.ofReal (Euclidean.inverseVolumeFactor d)
  let μ := (volume : Measure (Euclidean.Space d))
  have h := Measure.measurePreserving_neg (volume : Measure (Euclidean.Space d))
  change MeasurePreserving Neg.neg (c • μ) (c • μ)
  exact ⟨h.measurable,(Measure.map_smul c μ Neg.neg).trans
    (congrArg (fun ν : Measure (Euclidean.Space d) => c • ν) h.map_eq)⟩

theorem Transport.cancel (f g : H i) : ⟪g,b.B f g⟫ = 0 := by
  rcases i with ⟨d,r⟩
  cases r with
  | torus =>
    letI := lattice_sfinite d.val
    exact (lattice_grid d.val).cancel (B := b.B) (lattice_neg d.val) (lattice_add d.val) b.law f g
  | wholeSpace =>
    letI := continuum_sfinite d.val
    exact (continuum_grid d.val).cancel (B := b.B)
      (continuum_neg d.val) (continuum_add d.val) b.law f g

theorem Transport.estimate : ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f g : H i, ‖b.B f g‖ ≤
    C * Real.sqrt ((spec i).moment 0 f + (spec i).moment n f) *
      Real.sqrt ((spec i).moment 2 g) := by
  rcases i with ⟨d,r⟩
  cases r with
  | torus =>
    letI := lattice_sfinite d.val
    exact (lattice_grid d.val).estimate (B := b.B) b.law
  | wholeSpace =>
    letI := continuum_sfinite d.val
    exact (continuum_grid d.val).estimate (B := b.B) b.law

def Transport.ops : Operators i where
  B := b.B
  test := b.test
  core := b.core
  order := b.estimate.choose
  C := b.estimate.choose_spec.choose
  Cnn := b.estimate.choose_spec.choose_spec.1
  product := b.estimate.choose_spec.choose_spec.2
  boundary := fun f g => boundary_periodic (b.cancel f g)

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
