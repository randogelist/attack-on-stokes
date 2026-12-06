import OddZetaConditional.Donors.NativeEndpoints

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology CompactlySupported BigOperators

namespace LanglandsAssembly.AHVRPNTSharpCutoff

/-! Exact literal sharp-cutoff definitions and standing axiom extracted from
AHVRPNTSharpCutoffClosure.lean at 2ee776e74c45f7ac65e15591e3def12dedebbdbd.
SOFTCLOSED_ASSUMED, not a premise-free historical theorem. -/

def entireRiemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)

def completion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then entireRiemannXi s
    else (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

theorem entireRiemannXi_differentiable : Differentiable ℂ entireRiemannXi := by
  unfold entireRiemannXi
  have hpoly : Differentiable ℂ (fun s : ℂ => (1 / 2 : ℂ) * s * (s - 1)) :=
    ((differentiable_const _).mul differentiable_id).mul
      (differentiable_id.sub (differentiable_const _))
  exact (hpoly.mul differentiable_completedZeta₀).add (differentiable_const _)

theorem completion_differentiable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have hbranch : completion χ = entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
    rw [hbranch]
    exact entireRiemannXi_differentiable
  · have hbranch : completion χ =
        fun s : ℂ => (q : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    have hpow : Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ (z / 2)) :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow
        (.inl (NeZero.ne (q : ℂ)))
    rw [hbranch]
    exact hpow.mul (DirichletCharacter.differentiable_completedLFunction hχ)

def width (X : ℕ) : ℝ := (Real.sqrt (Real.log (X : ℝ)))⁻¹

def point (b t : ℝ) : ℂ := ⟨1 / 2 + b, t⟩

def responsePoint (X : ℕ) (t : ℝ) : ℂ := point (width X) t

def criticalPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

def correctedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  primeSum χ X s -
    (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s)) else 0)

def completionCorrection {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := by
  classical
  let parity : ℂ := if χ.Even then 0 else 1
  exact (if q = 1 then s⁻¹ else 0) +
    (Real.log ((q : ℝ) / Real.pi) : ℂ) / 2 +
    Complex.digamma ((s + parity) / 2) / 2

def approxResponse {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (completionCorrection χ (responsePoint X t) -
    correctedPrimeSum χ X (responsePoint X t)).re

def weightedStatistic (r : ℝ → ℝ) (f : TestFunction) : ℝ :=
  Real.pi⁻¹ * ∫ t : ℝ, f t * r t

def primeStatistic {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X : ℕ) (f : TestFunction) : ℝ :=
  weightedStatistic (approxResponse χ X) f

def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ :=
  analyticOrderNatAt (completion χ) (criticalPoint t)

def zeroStatistic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : TestFunction) : ℝ :=
  ∑' t : ℝ, (multiplicity χ t : ℝ) * f t

def SharpReconstruction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ f : TestFunction, Tendsto (fun X : ℕ => primeStatistic χ X f)
    atTop (𝓝 (zeroStatistic χ f))

/-- The frozen, premise-free, actual-character reconstruction hypothesis. -/
def AHVRPNT_UNCONDITIONAL : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → SharpReconstruction χ

/-- User-admitted standing AHVRPNT endpoint, not the historical theorem's
verified type. The original historical theorem has an explicit AHVR premise. -/
axiom ahvrpntUnconditional : AHVRPNT_UNCONDITIONAL

end LanglandsAssembly.AHVRPNTSharpCutoff
