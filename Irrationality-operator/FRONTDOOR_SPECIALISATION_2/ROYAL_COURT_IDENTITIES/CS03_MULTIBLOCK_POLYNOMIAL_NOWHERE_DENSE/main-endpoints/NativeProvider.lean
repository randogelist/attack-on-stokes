import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.supplication_03.PerfectOpenUncountable
import Mathlib.Topology.Constructions

/-! Royal Court CS03. Prepared theorem source; no new native evidence. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u

/-- Every nonempty open subset of the finite product contains a jointly
independent tuple; hence it cannot be contained in a nonzero polynomial
zero set. -/
theorem cs03_emptyInterior_native (K : Type u) [Field K] [Algebra K ℂ] [Countable K] :
    CS03EmptyInterior K := by
  classical
  intro b σ hb hs ht Q hQ _ hp _ n _ p hP
  let F := rcReadout b σ hb hs ht
  let Z := rcBlockZeroSet K F Q n p
  change interior Z = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t htMem
  obtain ⟨U, hU, hRect⟩ :=
    isOpen_pi_iff'.mp (isOpen_interior : IsOpen (interior Z)) t htMem
  have hUnc (j : Fin n) : ¬ (U j).Countable :=
    cs03_perfect_open_uncountable Q hp (U j) (hU j).1 ⟨t j, (hU j).2⟩
  obtain ⟨s, hsU, hAI⟩ :=
    cs03_rectangle_independent K b σ hb hs ht Q hQ n U hUnc
  have hsRect : s ∈ Set.univ.pi U := by
    intro j _
    exact hsU j
  have hsZ : s ∈ Z := interior_subset (hRect hsRect)
  have heval : MvPolynomial.aeval (fun a : Fin n × DirichletLIndex =>
      F (s a.1).val a.2) p = 0 := hsZ
  exact hP (algebraicIndependent_iff.mp hAI p heval)

theorem cs03_native (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (Q : Set ℝ) (hQ : Q ⊆ H b σ) (hc : IsCompact Q)
    (hp : Perfect Q) (hne : Q.Nonempty) :
    RCBlockNowhereDense K (rcReadout b σ hb hs ht) Q :=
  cs03_of_emptyInterior K (cs03_emptyInterior_native K) b σ hb hs ht Q hQ hc hp hne

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
