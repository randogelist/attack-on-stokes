import Spine.Bridges.M4_1R

/-! # M4.2R · Euclidean critical Duhamel response

Scope. Fix n≥2, s=n/2−1, ν,T>0 in the indicated domain. Retain the inhomogeneous low block and
Lebesgue shell bounds.

Registered identity. On ℝⁿ, ‖Q‖≤κ=Dν⁻¹ᐟ²c² for c=(1+νT)^(3/4)ν^(−1/4), and
‖(I−2Q(u,·))⁻¹‖≤2Σ_{j=0}^{m_R}(1+4κR)^j on ‖u‖≤R, m_R=max(1,ceil((4κR)^4)).

Proof status in the dossier. Derived on the registered inputs. The Euclidean 3D Fourier inputs
are compatible with the physical sign and scaling. They do not prove the n-dimensional critical
response, which uses the low block, native Stokes coordinates and causal cell factorization.

Dossier: endpoints/subspines/M4.2R.md
-/

namespace AttackOnStokes.Bridges.M4_2R

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  nu : ℝ
  horizon : ℝ
  productConstant : ℝ
  embedding : ℝ
  kappa : ℝ
  blocks : ℝ → ℕ
  productNorm : X → X → ℝ
  alphaNorm : X → ℝ
  duhamel : X → X → X
  trace : X → A
  linear : X → X → X
  inverse : X → X → X
  inverseNorm : X → ℝ
  signedStokes : X → X → X

variable {A X : Type*} [Zero A] [NormedAddCommGroup X] [NormedSpace ℝ X] (ctx : Context A X)

/-- Euclidean convolution is bounded H^α×H^α→H^s for s=n/2−1, α=(n−1)/2. Inputs:
fourierIntegralInv_mul_fourier. -/
def step1 : Prop :=
  ∀ u v, ctx.productNorm u v ≤ ctx.productConstant * ctx.alphaNorm u * ctx.alphaNorm v

/-- Signed retarded convection maps the physical graph into its zero-trace subspace. Inputs: S1,
norm_rieszSymbol_le, fourierIntegralInv_heatGaussian. -/
def step2 : Prop :=
  ((∀ u v, ctx.trace (ctx.duhamel u v) = 0 ∧ ‖ctx.duhamel u v‖ ≤ ctx.kappa * ‖u‖ * ‖v‖) ∧ ctx.kappa
    = ctx.productConstant * (Real.sqrt ctx.nu)⁻¹ * ctx.embedding ^ 2) ∧ ctx.embedding = (1 + ctx.nu
    * ctx.horizon) ^ (3 / 4 : ℝ) * ctx.nu ^ (-(1 / 4 : ℝ)) ∧ ∀ u v, ctx.duhamel u v =
    -ctx.signedStokes u v

/-- The Euclidean linear response is invertible without a global smallness assumption. Inputs: S2. -/
def step3 : Prop :=
  (∀ u v, ctx.linear u v = v - (2 : ℝ) • ctx.duhamel u v) ∧ (∀ u v, ctx.linear u (ctx.inverse u v) =
    v ∧ ctx.inverse u (ctx.linear u v) = v)

/-- Both inverse laws follow from a finite nilpotent factorization. Inputs: S3. -/
def step4 : Prop :=
  ∀ R : ℝ, 0 ≤ R → ctx.blocks R = max 1 ⌈(4 * ctx.kappa * R) ^ 4⌉₊ ∧ ∀ u, ‖u‖ ≤ R → ctx.inverseNorm
    u ≤ 2 * ∑ j ∈ Finset.range (ctx.blocks R + 1), (1 + 4 * ctx.kappa * R) ^ j

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx ∧ (∀ u v, ctx.linear u (ctx.inverse u v) = v ∧ ctx.inverse u (ctx.linear u v) = v) ∧
    step4 ctx

end

end AttackOnStokes.Bridges.M4_2R
