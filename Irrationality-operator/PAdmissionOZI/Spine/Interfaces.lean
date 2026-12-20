import Mathlib
import Mathlib.Topology.Basic

namespace PAdmissionOZI

open scoped Topology

structure ObservableSystem where
  Observable : Type
  value : Observable → ℝ
  Nonconstant : Observable → Prop
  Algebraic : ℝ → Prop
  zero_algebraic : Algebraic 0
  twistedProduct : Observable → ℕ → ℂ → ℂ
  /-- Proof that the tsum-defined initial product and derivative series
      are the intended convergent analytic objects for this observable
      and modulus. -/
  initialAnalytic : Observable → ℕ → Prop
  twistedLogDerivative : Observable → ℕ → ℝ → ℂ
  untwistedLogDerivative : ℕ → ℝ → ℂ
  rationalPhaseCollapse :
    ∀ f j a q, 0 < q →
      q ∣ Nat.factorial j →
      0 < Nat.factorial j →
      value f = (a : ℝ) / (q : ℝ) →
      ∀ σ : ℝ,
        twistedLogDerivative f j σ = untwistedLogDerivative j σ
  initialProductLogDerivativeIdentity :
    ∀ f j, initialAnalytic f j →
      ∀ σ : ℝ, 1 < σ →
        twistedLogDerivative f j σ =
          -deriv (fun z : ℂ => twistedProduct f j z) (σ : ℂ) /
            twistedProduct f j (σ : ℂ)

def IsRationalValue (x : ℝ) : Prop :=
  ∃ a : ℤ, ∃ q : ℕ, 0 < q ∧ x = (a : ℝ) / (q : ℝ)

def WeakAbelianLimit (D : ℝ → ℂ) : Prop :=
  Filter.Tendsto
    (fun σ : ℝ => ((σ - 1 : ℝ) : ℂ) * D σ)
    (nhdsWithin 1 (Set.Ioi 1))
    (𝓝 (0 : ℂ))

/-- The literal strong KGRH CX: a holomorphic, zero-free continuation
    of the actual KINGS product to the critical half-plane. -/
structure StrongKGRHContinuation
    (S : ObservableSystem) (f : S.Observable) (j : ℕ) where
  continuation : ℂ → ℂ
  initialAnalyticCertificate : S.initialAnalytic f j
  holomorphicOnCriticalHalfPlane :
    AnalyticOnNhd ℂ continuation
      {z : ℂ | (1 / 2 : ℝ) < z.re}
  zeroFreeOnCriticalHalfPlane :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re → continuation z ≠ 0
  agreesWithInitialProduct :
    ∀ z : ℂ, 1 < z.re →
      S.twistedProduct f j z = continuation z

/-- Analytic upgrade of a zero-free continuation. The additional fields
    are standard analytic compatibility obligations: the initial
    logarithmic-derivative identity and the analytic continuation of
    that logarithmic derivative to s=1. -/
structure StrongKGRHCertificate
    (S : ObservableSystem) (f : S.Observable) (j : ℕ)
    extends StrongKGRHContinuation S f j where
  initialProductLogDerivativeIdentity :
    ∀ σ : ℝ, 1 < σ →
      S.twistedLogDerivative f j σ =
        -deriv (fun z : ℂ => S.twistedProduct f j z) (σ : ℂ) /
          S.twistedProduct f j (σ : ℂ)
  continuedLogDerivative : ℂ → ℂ
  continuedLogDerivative_eq_logderiv :
    ∀ z : ℂ, (1 / 2 : ℝ) < z.re →
      continuedLogDerivative z =
        -deriv continuation z / continuation z
  agreesWithInitialLogDerivative :
    ∀ σ : ℝ, 1 < σ →
      S.twistedLogDerivative f j σ =
        continuedLogDerivative (σ : ℂ)

/-- Stage C0: cofinal strong zero-free continuation, the explicit CX. -/
def StrongKGRHZeroFreeCofinal (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHContinuation S f j)

/-- The classical analytic upgrade from the zero-free continuation to
    the boundary-regular logarithmic-derivative certificate. -/
def StrongKGRHAnalyticUpgrade (S : ObservableSystem) : Prop :=
  ∀ f j, StrongKGRHContinuation S f j →
    Nonempty (StrongKGRHCertificate S f j)

/-- Stage C1: cofinal continuation certificates carrying the analytic
    logarithmic-derivative upgrade required by the receiver. -/
def StrongKGRHCofinal (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧ Nonempty (StrongKGRHCertificate S f j)

/-- Derive the full C₁ certificate from C₀ and the initial-series
    logarithmic-derivative identity. Equality of the continuation and
    initial product on the open half-plane transfers their derivatives. -/
theorem strongKGRHAnalyticUpgrade_of_initialIdentity
    (S : ObservableSystem) :
    StrongKGRHAnalyticUpgrade S := by
  intro f j hcont
  refine ⟨{
      toStrongKGRHContinuation := hcont
      initialProductLogDerivativeIdentity := ?_
      continuedLogDerivative :=
        fun z => -deriv hcont.continuation z / hcont.continuation z
      continuedLogDerivative_eq_logderiv := by
        intro z hz
        rfl
      agreesWithInitialLogDerivative := ?_ }⟩
  · intro σ hσ
    exact S.initialProductLogDerivativeIdentity
      f j hcont.initialAnalyticCertificate σ hσ
  · intro σ hσ
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (σ : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simpa using hσ
    have hEq :
        (fun z : ℂ => hcont.continuation z) =ᶠ[𝓝 (σ : ℂ)]
          (fun z => S.twistedProduct f j z) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact (hcont.agreesWithInitialProduct z hz).symm
    have hderivEq :
        deriv hcont.continuation (σ : ℂ) =
          deriv (fun z : ℂ => S.twistedProduct f j z) (σ : ℂ) :=
      hEq.deriv_eq
    have hvalueEq :
        hcont.continuation (σ : ℂ) =
          S.twistedProduct f j (σ : ℂ) :=
      (hcont.agreesWithInitialProduct (σ : ℂ) hσ).symm
    calc
      S.twistedLogDerivative f j σ =
          -deriv (fun z : ℂ => S.twistedProduct f j z) (σ : ℂ) /
            S.twistedProduct f j (σ : ℂ) :=
        S.initialProductLogDerivativeIdentity
          f j hcont.initialAnalyticCertificate σ hσ
      _ = -deriv hcont.continuation (σ : ℂ) /
            hcont.continuation (σ : ℂ) := by
        rw [hderivEq.symm, hvalueEq.symm]

/-- C0 plus the analytic upgrade gives the packaged C1 certificates. -/
theorem strongKGRHAnalyticUpgrade_of_cofinal
    (S : ObservableSystem)
    (hC0 : StrongKGRHZeroFreeCofinal S)
    (hUpgrade : StrongKGRHAnalyticUpgrade S) :
    StrongKGRHCofinal S := by
  intro f hf J hJ2
  obtain ⟨j, hJ, ⟨hcont⟩⟩ := hC0 f hf J hJ2
  exact ⟨j, hJ, hUpgrade f j hcont⟩

def WeakKingsCofinal (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ∀ J : ℕ, 2 ≤ J →
    ∃ j : ℕ, J ≤ j ∧
      WeakAbelianLimit (S.twistedLogDerivative f j)

def PolynomialObservableIrrationality (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ¬ IsRationalValue (S.value f)

def PolynomialObservableTranscendence (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → ¬ S.Algebraic (S.value f)

def OZI (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f → S.value f ≠ 0

structure FactorialCofinality where
  eventually_dvd_factorial :
    ∀ q : ℕ, 0 < q →
      ∃ J : ℕ, 2 ≤ J ∧
        ∀ j : ℕ, J ≤ j → q ∣ Nat.factorial j

/-- Every positive denominator divides all sufficiently large
    factorials; the lower bound two also keeps the KINGS modulus valid. -/
def natFactorialCofinality : FactorialCofinality where
  eventually_dvd_factorial := by
    intro q hq
    refine ⟨max 2 q, le_max_left _ _, ?_⟩
    intro j hj
    exact Nat.dvd_factorial hq (by omega)

structure PNTAbelianProvider (S : ObservableSystem) where
  untwistedAbelianLimit :
    ∀ j : ℕ, 2 ≤ j →
      Filter.Tendsto
        (fun σ : ℝ =>
          ((σ - 1 : ℝ) : ℂ) * S.untwistedLogDerivative j σ)
        (nhdsWithin 1 (Set.Ioi 1))
        (𝓝 (1 : ℂ))

def MinimalPolynomialComposition (S : ObservableSystem) : Prop :=
  ∀ f, S.Nonconstant f →
    S.Algebraic (S.value f) →
      ∃ g, S.Nonconstant g ∧ S.value g = 0

end PAdmissionOZI
