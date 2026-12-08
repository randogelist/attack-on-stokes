import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS01_KX04_POLYNOMIAL_FIBERS.SUB_PACKAGE_MAIN
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.Ring.Basic

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


def rcBlockEval (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) {Q : Set ℝ} {n : ℕ}
    (p : MvPolynomial (Fin n × DirichletLIndex) K) (t : Fin n → Q) : ℂ :=
  MvPolynomial.aeval (fun a : Fin n × DirichletLIndex =>
    F (t a.1).val a.2) p

def rcBlockZeroSet (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ) (n : ℕ)
    (p : MvPolynomial (Fin n × DirichletLIndex) K) : Set (Fin n → Q) :=
  {t | rcBlockEval K F p t = 0}

def RCBlockNowhereDense (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : MvPolynomial (Fin n × DirichletLIndex) K,
    p ≠ 0 → IsClosed (rcBlockZeroSet K F Q n p) ∧
      interior (rcBlockZeroSet K F Q n p) = ∅

/-- Temporary explicit proof obligation: only empty interior, not closedness. -/
def CS03EmptyInterior (K : Type u) [Field K] [Algebra K ℂ] [Countable K] : Prop :=
  ∀ (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (Q : Set ℝ), Q ⊆ H b σ → IsCompact Q → Perfect Q → Q.Nonempty →
    ∀ n : ℕ, 0 < n → ∀ p : MvPolynomial (Fin n × DirichletLIndex) K,
      p ≠ 0 → interior (rcBlockZeroSet K (rcReadout b σ hb hs ht) Q n p) = ∅

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
