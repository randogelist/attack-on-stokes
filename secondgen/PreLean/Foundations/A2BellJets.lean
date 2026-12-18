import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A2 — Complete exponential Bell polynomial recurrence

The recurrence is total and structurally indexed by n. The canonical
sequence uses well-founded recursion with a bounded lookup. The
analytic jet formula requires a local logarithm chart.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

def bellStep (B : ℕ → MvPolynomial ℕ ℚ) (n : ℕ) :
    MvPolynomial ℕ ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    MvPolynomial.C (Nat.choose n j : ℚ) *
      B (n - j) * MvPolynomial.X (j + 1)

def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  B 0 = 1 ∧ ∀ n, B (n + 1) = bellStep B n

structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value

def BellRecurrenceUnique : Prop :=
  ∀ B C : ℕ → MvPolynomial ℕ ℚ,
    SatisfiesBellRecurrence B →
    SatisfiesBellRecurrence C →
    ∀ n, B n = C n

def LogJetCompatibility
    (g : ℂ → ℂ) (u : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ j, iteratedDeriv (j + 1) g z = u j

def LocalLogChart (f g : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∀ w ∈ U, f w = Complex.exp (g w)

/-- Evaluation of the universal Bell polynomial at the supplied jet. -/
structure JetEvaluation (u : ℕ → ℂ) where
  evaluate : MvPolynomial ℕ ℚ →+* ℂ
  evaluate_X : ∀ i,
    evaluate (MvPolynomial.X i) =
      if i = 0 then 0 else u (i - 1)

/-- The analytic identity, conditional on a compatible local logarithm
and a ring-hom evaluation agreeing with its derivative coordinates. -/
def AnalyticBellJetTarget
    (f g : ℂ → ℂ) (u : ℕ → ℂ)
    (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  ∀ (J : JetEvaluation u) z,
    LocalLogChart f g z →
    LogJetCompatibility g u z →
    ∀ m,
      iteratedDeriv m f z = f z * J.evaluate (B m)



theorem bellRecurrence_unique : BellRecurrenceUnique := by
  intro B C hB hC n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hB.1.trans hC.1.symm
    | succ k =>
      rw [hB.2 k, hC.2 k]
      unfold bellStep
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (k - j) (Nat.lt_succ_of_le (Nat.sub_le k j))]

/-- Guard the lookup so that recursion decreases at every input. -/
def canonicalBell : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 => bellStep (fun i => if _h : i ≤ n then canonicalBell i else 0) n
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _h

theorem canonicalBell_recurrence : SatisfiesBellRecurrence canonicalBell := by
  constructor
  · rw [canonicalBell]
  · intro n
    rw [canonicalBell]
    unfold bellStep
    apply Finset.sum_congr rfl
    intro j _
    simp [Nat.sub_le n j]

def canonicalSequence : BellSequence :=
  ⟨canonicalBell, canonicalBell_recurrence⟩

theorem bell_existsUnique : ∃! B, SatisfiesBellRecurrence B := by
  refine ⟨canonicalBell, canonicalBell_recurrence, ?_⟩
  intro B hB
  exact funext (bellRecurrence_unique B canonicalBell hB canonicalBell_recurrence)

/-- Supply both the normalized polynomial sequence and local smoothness.
The original target is still available for compatibility. -/
def SmoothBellJetTarget
    (f g : ℂ → ℂ) (u : ℕ → ℂ) (B : BellSequence) : Prop :=
  ∀ (J : JetEvaluation u) (z : ℂ),
    LocalLogChart f g z →
    (∀ n : ℕ, ContDiffAt ℂ n g z) →
    LogJetCompatibility g u z →
    ∀ m : ℕ, iteratedDeriv m f z = f z * J.evaluate (B.value m)

theorem normalized_constant (B : BellSequence) {u : ℕ → ℂ}
    (J : JetEvaluation u) (w : ℂ) :
    w * J.evaluate (B.value 0) = w := by
  rw [B.recurrence.1, map_one, mul_one]

/-- The variable X (j + 1) records the (j + 1)-st derivative of g. -/
def canonicalEvaluation (u : ℕ → ℂ) : JetEvaluation u where
  evaluate := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ)
    (fun i : ℕ => if i = 0 then 0 else u (i - 1))
  evaluate_X i := MvPolynomial.eval₂Hom_X' (algebraMap ℚ ℂ)
    (fun k : ℕ => if k = 0 then 0 else u (k - 1)) i

open Filter Topology in
/-- Write the derivative as g' * f so that the Leibniz sum is indexed
in the same order as the Bell recurrence. -/
theorem smoothBellJet (f g : ℂ → ℂ) (u : ℕ → ℂ) (B : BellSequence) :
    SmoothBellJetTarget f g u B := by
  intro J z hchart hg hu m
  obtain ⟨U, hU, hz, he⟩ := hchart
  have heq : f =ᶠ[𝓝 z] (fun w => Complex.exp (g w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact he w hw
  have h1 : ContDiffAt ℂ 1 g z := by simpa using hg 1
  have hdf : deriv f =ᶠ[𝓝 z] (deriv g * f) := by
    filter_upwards [heq.deriv, heq, h1.eventually (by simp)] with w hd hw hc
    rw [hd, deriv_cexp hc.differentiableAt_one, Pi.mul_apply, hw, mul_comm]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [iteratedDeriv_zero, normalized_constant]
    | succ n =>
      have hdg : ContDiffAt ℂ n (deriv g) z :=
        (hg (n + 1)).derivWithin (by simp)
      have hf : ContDiffAt ℂ n f z := (hg n).cexp.congr_of_eventuallyEq heq
      rw [iteratedDeriv_succ', hdf.iteratedDeriv_eq n, iteratedDeriv_mul hdg hf,
        B.recurrence.2 n, bellStep, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hx : J.evaluate (MvPolynomial.X (j + 1)) = u j := by
        simp [J.evaluate_X]
      rw [← iteratedDeriv_succ' (n := j), hu j,
        ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j))]
      simp only [map_mul, map_natCast, hx]
      ac_rfl

/-- No external Bell sequence or jet evaluation is needed. -/
theorem canonical_bell_jet {f g : ℂ → ℂ} {z : ℂ} (hchart : LocalLogChart f g z)
    (hg : ∀ n : ℕ, ContDiffAt ℂ n g z) (m : ℕ) :
    iteratedDeriv m f z = f z *
      (canonicalEvaluation (fun j => iteratedDeriv (j + 1) g z)).evaluate (canonicalBell m) :=
  smoothBellJet f g (fun j => iteratedDeriv (j + 1) g z) canonicalSequence
    (canonicalEvaluation _) z hchart hg (fun _ => rfl) m

end Secondgen.Foundations.A2
