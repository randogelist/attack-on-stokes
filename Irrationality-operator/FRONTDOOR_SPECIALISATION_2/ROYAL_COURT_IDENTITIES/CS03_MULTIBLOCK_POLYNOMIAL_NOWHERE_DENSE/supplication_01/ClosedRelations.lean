import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.«main-endpoints».Endpoint

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


theorem cs03_block_eval_continuous (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ)
    (hF : ∀ i : DirichletLIndex, ContinuousOn (fun x : ℝ => F x i) Q)
    (n : ℕ) (p : MvPolynomial (Fin n × DirichletLIndex) K) :
    Continuous (rcBlockEval K F (Q := Q) p) := by
  classical
  refine MvPolynomial.induction_on
    (motive := fun p : MvPolynomial (Fin n × DirichletLIndex) K =>
      Continuous (rcBlockEval K F (Q := Q) p)) p ?_ ?_ ?_
  · intro a
    simpa [rcBlockEval] using
      (continuous_const : Continuous (fun _ : Fin n → Q => algebraMap K ℂ a))
  · intro p q hp hq
    simpa only [rcBlockEval, map_add] using hp.add hq
  · intro p i hp
    have hi : Continuous (fun t : Fin n → Q => F (t i.1).val i.2) :=
      (hF i.2).domRestrict.comp (continuous_apply i.1)
    simpa only [rcBlockEval, map_mul, MvPolynomial.aeval_X] using hp.mul hi

theorem cs03_block_zero_closed (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ)
    (hF : ∀ i : DirichletLIndex, ContinuousOn (fun x : ℝ => F x i) Q)
    (n : ℕ) (p : MvPolynomial (Fin n × DirichletLIndex) K) :
    IsClosed (rcBlockZeroSet K F Q n p) := by
  change IsClosed ((rcBlockEval K F (Q := Q) p) ⁻¹' ({0} : Set ℂ))
  exact isClosed_singleton.preimage (cs03_block_eval_continuous K F Q hF n p)

theorem cs03_of_emptyInterior (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (hInterior : CS03EmptyInterior K)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (Q : Set ℝ) (hQ : Q ⊆ H b σ) (hc : IsCompact Q)
    (hp : Perfect Q) (hne : Q.Nonempty) :
    RCBlockNowhereDense K (rcReadout b σ hb hs ht) Q := by
  intro n hn p hP
  exact ⟨cs03_block_zero_closed K _ Q
    (fun i => (cs01_real_readout_continuousOn b σ hb hs ht i).mono hQ) n p,
    hInterior b σ hb hs ht Q hQ hc hp hne n hn p hP⟩

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
