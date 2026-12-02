import Spine.Bridges.Prelude

/-! # M5.1 · GGH_SMOOTH_SOLENOIDAL_FRECHET_LIE

Scope. Use S as the real, solenoidal intersection of a countable cofinal Sobolev scale, with
periodic zero mean or Euclidean H∞. The inclusions identify the same distributions, and each
required safe order has the physical Sobolev multiplication estimate.

Registered identity. [h,k]=Dk[h]−Dh[k],   [D_h,D_k]=D_[h,k],   Σ_cyclic[h,[k,ℓ]]=0 on S.

Proof status in the dossier. Derived on the registered inputs. The source spaces have specified
dimensions/models and safe-order hypotheses; the general tower requires the registered Sobolev
products and distributional inclusions. The continuous bracket acts in the smooth Fréchet
topology and costs a derivative.

Dossier: endpoints/subspines/M5.1.md
-/

namespace AttackOnStokes.Bridges.M5_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (S F : Type*) where
  core : Set S
  bracket : S → S → S
  derivative : S → S → S
  action : S → F → F
  seminorm : ℕ → S → ℝ

variable {S F : Type*} [MetricSpace S] [AddCommGroup S] [Module ℝ S] [Sub F] (ctx : Context S F)

/-- The real solenoidal smooth core S is a Fréchet space. Inputs: both_spaces_frechet,
solenoidal_iff_fourier_transverse. -/
def step1 : Prop :=
  CompleteSpace S ∧ (∀ n h k, 0 ≤ ctx.seminorm n h ∧ ctx.seminorm n (h + k) ≤ ctx.seminorm n h +
    ctx.seminorm n k) ∧ (∀ n (r : ℝ) h, ctx.seminorm n (r • h) = |r| * ctx.seminorm n h) ∧ ∀ U : Set
    S, IsOpen U ↔ ∀ h ∈ U, ∃ n (r : ℝ), 0 < r ∧ ∀ k, ctx.seminorm n (k - h) < r → k ∈ U

/-- The vector-field bracket takes values in S and is jointly continuous. Inputs: S1,
productHq_norm, productHq_ae, advectionField_field. -/
def step2 : Prop :=
  Continuous (fun p : S × S => ctx.bracket p.1 p.2) ∧ ∀ h ∈ ctx.core, ∀ k ∈ ctx.core, ctx.bracket h
    k ∈ ctx.core

/-- The commutator identity gives Jacobi. Inputs: S2, advectionField_field. -/
def step3 : Prop :=
  (∀ h k f, ctx.action h (ctx.action k f) - ctx.action k (ctx.action h f) = ctx.action (ctx.bracket
    h k) f) ∧ ∀ h k l, ctx.bracket h (ctx.bracket k l) + ctx.bracket k (ctx.bracket l h) +
    ctx.bracket l (ctx.bracket h k) = 0

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ h k, ctx.bracket h k = ctx.derivative k h - ctx.derivative h k) ∧ ∀ h k l, ctx.bracket h
    (ctx.bracket k l) + ctx.bracket k (ctx.bracket l h) + ctx.bracket l (ctx.bracket h k) = 0

end

end AttackOnStokes.Bridges.M5_1
