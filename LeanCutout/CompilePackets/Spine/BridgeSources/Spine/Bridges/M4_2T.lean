import Spine.Bridges.PeriodicInterpolation
import Spine.Bridges.CellHolder
import Spine.Bridges.LatticeProduct
import Spine.Bridges.M4_1T

/-! # M4.2T · Periodic critical Duhamel response

Scope. Fix n≥2, s=n/2−1, ν,T>0 in the indicated domain. Record the homogeneous critical metric
on the mean-zero torus for CH01, preserving its original data radius.

Registered identity. On Tⁿ, ‖Q‖≤κ=Dν⁻¹ᐟ²c² and ‖(I−2Q(u,·))⁻¹‖≤2Σ_{j=0}^{m_R}(1+4κR)^j for
‖u‖≤R, m_R=max(1,ceil((4κR)^4)).

Proof status in the dossier. Derived on the registered inputs. The cutout supplies a T³
projected estimate and the native lattice sign. General critical shell bounds, interval-uniform
response and the finite-block inverse are the additional steps for arbitrary periodic d.

Dossier: endpoints/subspines/M4.2T.md
-/

namespace AttackOnStokes.Bridges.M4_2T

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  nu : ℝ
  productConstant : ℝ
  embedding : ℝ
  kappa : ℝ
  blocks : ℝ → ℕ
  productNorm : X → X → ℝ
  alphaNorm : X → ℝ
  duhamel : X → X → X
  trace : X → A
  linear : X → X →L[ℝ] X
  inverse : X → X →L[ℝ] X
  homogeneous : Bool
  signedStokes : X → X → X

variable {A X : Type*} [Zero A] [NormedAddCommGroup X] [NormedSpace ℝ X] (ctx : Context A X)

/-- Lattice shell estimates bound the physical periodic convection at critical order s=n/2−1.
Inputs: FINITE_CRITICAL_NEGATIVE_TRANSPORT_BOUND. -/
def step1 : Prop :=
  ∀ u v, ctx.productNorm u v ≤ ctx.productConstant * ctx.alphaNorm u * ctx.alphaNorm v

/-- The signed periodic Duhamel map has an explicitly calibrated finite-horizon norm. Inputs: S1,
finite_vector_weighted_fourier_interpolation, periodicGalerkinRhs. -/
def step2 : Prop :=
  ((∀ u v, ctx.trace (ctx.duhamel u v) = 0 ∧ ‖ctx.duhamel u v‖ ≤ ctx.kappa * ‖u‖ * ‖v‖) ∧ ctx.kappa
    = ctx.productConstant * (Real.sqrt ctx.nu)⁻¹ * ctx.embedding ^ 2) ∧ (if ctx.homogeneous then
    ctx.embedding = ctx.nu ^ (-(1 / 4 : ℝ)) else ctx.embedding = Real.sqrt (1 + (4 * Real.pi ^ 2)⁻¹)
    * ctx.nu ^ (-(1 / 4 : ℝ))) ∧ ∀ u v, ctx.duhamel u v = -ctx.signedStokes u v

/-- Causal time blocks give a two-sided inverse at every periodic u. Inputs: S2. -/
def step3 : Prop :=
  (∀ u v, ctx.linear u v = v - (2 : ℝ) • ctx.duhamel u v) ∧ (∀ u v, ctx.linear u (ctx.inverse u v) =
    v ∧ ctx.inverse u (ctx.linear u v) = v)

/-- The inverse bound is uniform on each fixed graph ball. Inputs: S3. -/
def step4 : Prop :=
  ∀ R : ℝ, 0 ≤ R → ctx.blocks R = max 1 ⌈(4 * ctx.kappa * R) ^ 4⌉₊ ∧
    ∀ u, ‖u‖ ≤ R → ‖ctx.inverse u‖ ≤
      2 * ∑ j ∈ Finset.range (ctx.blocks R + 1), (1 + 4 * ctx.kappa * R) ^ j

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

end

end AttackOnStokes.Bridges.M4_2T

namespace AttackOnStokes.Bridges.M4_2T

open MeasureTheory SobolevProduct CriticalConvolution
open scoped ENNReal

/-- In dimension n=d+2, each tensor component obeys the critical product
bound for the torus Fourier symbol, with the homogeneous choice available
for mean-zero inputs. LatticeProduct.polynomial_product identifies the
same counting integral with multiplication of the finite Fourier series. -/
theorem criticalTensorComponent (d : ℕ) (homogeneous : Bool) :
    let ρ := latticeRadius (n:=d+2) homogeneous
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f g : (Fin (d+2) → ℤ) → ℂ,
      MemLp f 2 Measure.count → MemLp g 2 Measure.count →
        (∀ z, Integrable (fun x => f x * g (z-x)) Measure.count) ∧
        energy Measure.count ρ d (fun z => ‖coefficient Measure.count f g z‖ₑ) ≤ K *
          energy Measure.count ρ (d+1) (fun x => ‖f x‖ₑ) * energy Measure.count ρ (d+1) (fun x => ‖g x‖ₑ) := by
  obtain ⟨K,hK,hs⟩ := SobolevProduct.periodic d homogeneous
  exact ⟨K,hK,fun f g h₂ h₂' => ⟨coefficient_integrable h₂ h₂',
    signed hs (measurable_of_countable f) (measurable_of_countable g)⟩⟩

#print axioms criticalTensorComponent
end AttackOnStokes.Bridges.M4_2T
