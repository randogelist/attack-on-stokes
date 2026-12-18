import PAdmissionOZI.Spine.Interfaces
import PAdmissionOZI.Spine.AperyMomentState

/-!
Concrete finite-polynomial carrier for the odd-zeta value specialization.

The prime-series map remains an explicit parameter. This module installs
the actual finite rational-polynomial evaluation at the real odd zeta
values, but does not yet define or prove the KINGS prime Dirichlet series.
-/

noncomputable section

namespace PAdmissionOZI

abbrev OddZetaPoly := MvPolynomial ℕ ℚ

/-- The finite rational-polynomial evaluation map on all odd-zeta values. -/
def oddZetaEval : OddZetaPoly →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval oddZetaReal

/-- A polynomial is nonconstant when it is not a constant polynomial.
    The definition is phrased as exclusion from the range of the constant
    embedding so the constant/nonconstant split is explicit. -/
def HasPositiveDegree (p : OddZetaPoly) : Prop :=
  ¬ ∃ c : ℚ, p = MvPolynomial.C c

/-- The carrier of finite nonconstant rational-polynomial observables. -/
abbrev OddZetaObservable :=
  {p : OddZetaPoly // HasPositiveDegree p}

/-- Evaluation of a finite polynomial observable at
    ζ(3), ζ(5), ζ(7), ... . -/
def observableValue (p : OddZetaObservable) : ℝ :=
  oddZetaEval p.1

/-- Concrete value-only observable system, parameterized by the actual
    KINGS product and logarithmic-derivative series. -/
def oddZetaObservableSystem
    (P : OddZetaObservable → ℕ → ℂ → ℂ)
    (D : OddZetaObservable → ℕ → ℝ → ℂ)
    (U : ℕ → ℝ → ℂ)
    (A : OddZetaObservable → ℕ → Prop)
    (hinitial :
      ∀ f j, A f j → ∀ σ : ℝ, 1 < σ →
        D f j σ =
          -deriv (fun z : ℂ => P f j z) (σ : ℂ) /
            P f j (σ : ℂ))
    (hphase :
      ∀ f j a q, 0 < q →
        q ∣ Nat.factorial j →
        0 < Nat.factorial j →
        observableValue f = (a : ℝ) / (q : ℝ) →
        ∀ σ : ℝ, D f j σ = U j σ) :
    ObservableSystem where
  Observable := OddZetaObservable
  value := observableValue
  Nonconstant := fun _ => True
  Algebraic := IsAlgebraic ℚ
  zero_algebraic := isAlgebraic_zero
  twistedProduct := P
  initialAnalytic := A
  twistedLogDerivative := D
  untwistedLogDerivative := U
  rationalPhaseCollapse := hphase
  initialProductLogDerivativeIdentity := hinitial

/-- Kernel-triviality formulation of algebraic independence for the
    finite rational-polynomial evaluation map. Nonzero constants are
    included; their evaluations are automatically nonzero. -/
def OddZetaValueOZI : Prop :=
  ∀ p : OddZetaPoly, p ≠ 0 → oddZetaEval p ≠ 0

/-- Standard polynomial-evaluation characterization of algebraic
    independence for the odd-zeta value family. -/
def OddZetaAlgebraicIndependence : Prop :=
  AlgebraicIndependent ℚ oddZetaReal

/-- Kernel-triviality of the polynomial evaluation map is equivalent to
    injectivity, hence to algebraic independence of the indexed values. -/
theorem oddZetaValueOZI_iff_algebraicIndependence :
    OddZetaValueOZI ↔ OddZetaAlgebraicIndependence := by
  change OddZetaValueOZI ↔ Function.Injective oddZetaEval
  constructor
  · intro h p q hpq
    by_contra hpq'
    have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq'
    have heval : oddZetaEval (p - q) = 0 := by
      simp [map_sub, hpq]
    exact (h (p - q) hne) heval
  · intro h p hp heval
    have hpzero : p = 0 := h (by simpa using heval)
    exact hp hpzero

theorem oddZetaValueOZI_iff_systemOZI
    (P : OddZetaObservable → ℕ → ℂ → ℂ)
    (D : OddZetaObservable → ℕ → ℝ → ℂ)
    (U : ℕ → ℝ → ℂ)
    (A : OddZetaObservable → ℕ → Prop)
    (hinitial :
      ∀ f j, A f j → ∀ σ : ℝ, 1 < σ →
        D f j σ =
          -deriv (fun z : ℂ => P f j z) (σ : ℂ) /
            P f j (σ : ℂ))
    (hphase :
      ∀ f j a q, 0 < q →
        q ∣ Nat.factorial j →
        0 < Nat.factorial j →
        observableValue f = (a : ℝ) / (q : ℝ) →
        ∀ σ : ℝ, D f j σ = U j σ) :
    OddZetaValueOZI ↔
      OZI (oddZetaObservableSystem P D U A hinitial hphase) := by
  classical
  constructor
  · intro h p _ hp
    have hpne : p.1 ≠ 0 := by
      intro hp0
      apply p.2
      exact ⟨0, by simpa [hp0]⟩
    exact h p.1 hpne hp
  · intro h p hp
    by_cases hnonconstant : HasPositiveDegree p
    · exact h ⟨p, hnonconstant⟩ trivial hp
    · obtain ⟨c, rfl⟩ : ∃ c : ℚ, p = MvPolynomial.C c := by
        simpa [HasPositiveDegree] using hnonconstant
      have hc : c ≠ 0 := by
        intro hc
        subst c
        apply hp
        simp
      have hcR : (c : ℝ) ≠ 0 := by
        exact_mod_cast hc
      simpa [oddZetaEval] using hcR

end PAdmissionOZI
