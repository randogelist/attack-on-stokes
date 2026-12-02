import Spine.Bridges.Prelude

/-! # WR05C-L1 · Weighted real solenoidal Fourier spaces

Scope. Use a symmetric frequency measure and even scalar weight m=δ+λ bounded below on retained
frequencies. Count nonzero lattice modes on the unit torus and use Lebesgue measure on Euclidean
space.

Registered identity. H^r_σ ≃ {c∈L²(m^r dμ) : c(−ξ)=conj(c(ξ)), ξ·c(ξ)=0}, and ‖P_R c−c‖_r→0.

Proof status in the dossier. Derived on the registered inputs. The sources realize separate
periodic and Euclidean specializations. The weighted real, transverse isometries at every real
order on both domains and their cutoff compatibility follow from the common argument.

Dossier: endpoints/subspines/WR05C-L1.md
-/

namespace AttackOnStokes.Bridges.WR05C_L1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (U B : Type*) where
  physical : Set U
  realCoeffs : Set B
  transverse : Set B
  fourier : U → B
  cutoff : ℕ → B → B
  physicalNormSq : ℝ → U → ℝ
  coefficientNormSq : ℝ → B → ℝ

variable {U B : Type*} [TopologicalSpace B] (ctx : Context U B)

/-- The physical Fourier scale is a real Hilbert space at each real order r. Inputs:
criticalSobolevRepr. -/
def step1 : Prop :=
  Set.BijOn ctx.fourier ctx.physical (ctx.realCoeffs ∩ ctx.transverse) ∧ ∀ r u, u ∈ ctx.physical →
    ctx.physicalNormSq r u = ctx.coefficientNormSq r (ctx.fourier u)

/-- Reality, solenoidality and their spectral truncations are closed constraints. Inputs: S1,
exists_fourier_complexify_iff_hermitian_eq, isClosed_hermitian, physical_coeff_solenoidal. -/
def step2 : Prop :=
  IsClosed ctx.realCoeffs ∧ IsClosed ctx.transverse ∧ ∀ n b, b ∈ ctx.realCoeffs ∩ ctx.transverse →
    ctx.cutoff n b ∈ ctx.realCoeffs ∩ ctx.transverse

/-- These coefficients realize the physical divergence-free distributions, including at negative r.
Inputs: S2, fourier_weak_derivative_distribution, divergence_field. -/
def step3 : Prop :=
  ∀ b ∈ ctx.realCoeffs ∩ ctx.transverse, ∃ u ∈ ctx.physical, ctx.fourier u = b

/-- Symmetric spectral cutoffs converge in each physical Sobolev norm. Inputs: S2,
criticalSobolevCutoff_tendsto. -/
def step4 : Prop :=
  ∀ b ∈ ctx.realCoeffs ∩ ctx.transverse, Filter.Tendsto (fun n => ctx.cutoff n b) Filter.atTop (nhds
    b)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  Set.BijOn ctx.fourier ctx.physical (ctx.realCoeffs ∩ ctx.transverse) ∧ (∀ r u, u ∈ ctx.physical →
    ctx.physicalNormSq r u = ctx.coefficientNormSq r (ctx.fourier u)) ∧ ∀ b ∈ ctx.realCoeffs ∩
    ctx.transverse, Filter.Tendsto (fun n => ctx.cutoff n b) Filter.atTop (nhds b)

end

end AttackOnStokes.Bridges.WR05C_L1
