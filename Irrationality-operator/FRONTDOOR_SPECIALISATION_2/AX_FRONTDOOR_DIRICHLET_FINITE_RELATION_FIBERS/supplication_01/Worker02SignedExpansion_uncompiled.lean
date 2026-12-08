import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.SubAxioms_uncompiled
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-! Independent signed-expansion donor. Only actual outer summability
is needed. No tail majorant, asymptotic or superlacunary domination input.
Native work-check pending. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- Finite linear combinations of summable signed differences yield the
actual signed series, with the undeformed L-values cancelling. -/
theorem ax06_worker02_signed_hasSum {b : ℕ} {σ : ℝ}
    (hs : DirichletLSeriesSummable b σ)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) :
    HasSum (ax06SubspineTerm g c d)
      (dirichletAffineValue b σ g d - dirichletAffineValue b σ g c) := by
  classical
  have hh : ∀ i ∈ g.support, HasSum
      (fun n : ℕ => g i * (dirichletLTerm b σ d i n - dirichletLTerm b σ c i n))
      (g i * ((∑' n : ℕ, dirichletLTerm b σ d i n) -
        ∑' n : ℕ, dirichletLTerm b σ c i n)) := by
    intro i hi
    exact (((hs d i).hasSum.sub (hs c i).hasSum)).mul_left (g i)
  have hsum := hasSum_sum (s := g.support) hh
  have hterm : (fun n : ℕ => ∑ i ∈ g.support,
      g i * (dirichletLTerm b σ d i n - dirichletLTerm b σ c i n)) =
      ax06SubspineTerm g c d := by
    funext n
    unfold ax06SubspineTerm Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dirichletLTerm, ax06SignedDigit, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  have hval : (∑ i ∈ g.support, g i *
      ((∑' n : ℕ, dirichletLTerm b σ d i n) -
        ∑' n : ℕ, dirichletLTerm b σ c i n)) =
      dirichletAffineValue b σ g d - dirichletAffineValue b σ g c := by
    unfold dirichletAffineValue Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold dirichletLSeries
    ring
  rw [hterm, hval] at hsum
  exact hsum

/-- AX06 SA01 follows directly from genuine convergence at the two codes.
The finite prefix vanishes, and the remaining first term is split off. -/
theorem ax06_worker02_signed_split {b : ℕ} {σ : ℝ}
    (hs : DirichletLSeriesSummable b σ)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ)
    (hpre : ∀ n : ℕ, n < j → c.1 n = d.1 n) :
    dirichletAffineValue b σ g d - dirichletAffineValue b σ g c =
      ax06SubspineTerm g c d j + ax06SubspineTail g c d j := by
  classical
  have h := ax06_worker02_signed_hasSum hs g c d
  have hsplit := h.summable.sum_add_tsum_nat_add (j + 1)
  have hz : (∑ n ∈ Finset.range j, ax06SubspineTerm g c d n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [ax06SubspineTerm, ax06SignedDigit, hpre n (Finset.mem_range.mp hn)]
  rw [Finset.sum_range_succ, hz, zero_add] at hsplit
  rw [← h.tsum_eq]
  exact hsplit.symm

/-- Exact frozen SA01 interface from the summability conjunct of AX04 alone. -/
theorem ax06_worker02_sa01_of_summable
    (hs : ∀ (b : ℕ) (σ : ℝ), 2 ≤ b → 0 < σ → σ < 1 →
      DirichletLSeriesSummable b σ) :
    AX06_SA01_SIGNED_EXPANSION := by
  intro b σ hb hσ hσ' g c d j hpre
  exact ax06_worker02_signed_split (hs b σ hb hσ hσ') g c d j hpre

end NumberTheory.FrontdoorSpecialisation2
