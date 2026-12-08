import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE_MAIN
import Mathlib.Data.Finsupp.Option
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# AX06: independently isolatable elementary sub-axiom providers

SA01 follows from actual DirichletLSeriesSummable alone.
SA03 follows from Option splitting and injective coefficient-field transport.
No AX03, AX04, AX05 native proof candidate is imported.
This optional source is outside the already submitted conditional work check.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- Finite interchange gives a HasSum, not merely an identity of totalized tsums. -/
theorem ax06_subspine_difference_hasSum {b : ℕ} {σ : ℝ}
    (hsum : DirichletLSeriesSummable b σ)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) :
    HasSum (ax06SubspineTerm g c d)
      (dirichletAffineValue b σ g d - dirichletAffineValue b σ g c) := by
  classical
  have hh : ∀ i ∈ g.support, HasSum
      (fun n : ℕ => g i * (dirichletLTerm b σ d i n - dirichletLTerm b σ c i n))
      (g i * ((∑' n : ℕ, dirichletLTerm b σ d i n) -
        ∑' n : ℕ, dirichletLTerm b σ c i n)) := by
    intro i hi
    exact ((hsum d i).hasSum.sub (hsum c i).hasSum).mul_left (g i)
  have hS := hasSum_sum (s := g.support) hh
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
  rw [hterm, hval] at hS
  exact hS

/-- SA01 needs no maximal-tail or superlacunary estimate. -/
theorem ax06_sa01_of_series_summable
    (hsum : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 → DirichletLSeriesSummable b σ) :
    AX06_SA01_SIGNED_EXPANSION := by
  intro b σ hb hs ht g c d j hpre
  classical
  have hS := ax06_subspine_difference_hasSum (hsum b σ hb hs ht) g c d
  have hsplit := hS.summable.sum_add_tsum_nat_add (j + 1)
  have hz : (∑ n ∈ Finset.range j, ax06SubspineTerm g c d n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [ax06SubspineTerm, ax06SignedDigit, hpre n (Finset.mem_range.mp hn)]
  rw [Finset.sum_range_succ, hz, zero_add] at hsplit
  calc
    _ = ∑' n : ℕ, ax06SubspineTerm g c d n := hS.tsum_eq.symm
    _ = _ := hsplit.symm

/-- SA03 is independent of every analytic AX premise. -/
theorem ax06_sa03_from_finsupp (K : Type*) [Field K] [Algebra K ℂ] :
    AX06_SA03_OPTION_SCALAR_IDENTITY K := by
  intro b σ h c
  classical
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hsupport : (ax06ComplexCoefficients K h).support = h.some.support :=
    Finsupp.support_mapRange_of_injective (map_zero (algebraMap K ℂ)) h.some hinj
  have hsum : (∑ i ∈ h.some.support, h.some i • dirichletLSeries b σ c i) =
      ∑ i ∈ (ax06ComplexCoefficients K h).support,
        ax06ComplexCoefficients K h i * dirichletLSeries b σ c i := by
    rw [hsupport]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Algebra.smul_def, ax06ComplexCoefficients, Finsupp.mapRange_apply]
  rw [Finsupp.linearCombination_option, Finsupp.linearCombination_apply]
  change h none • (1 : ℂ) +
      (∑ i ∈ h.some.support, h.some i • dirichletLSeries b σ c i) =
    algebraMap K ℂ (h none) +
      ∑ i ∈ (ax06ComplexCoefficients K h).support,
        ax06ComplexCoefficients K h i * dirichletLSeries b σ c i
  rw [hsum, Algebra.smul_def, mul_one]

/-- The subspine can be reduced to the one genuine local analytic obligation
once upstream summability is supplied. The frozen three-sub-axiom target remains. -/
theorem ax06_subspine_of_late_dominance
    (K : Type*) [Field K] [Algebra K ℂ]
    (hsum : ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 → DirichletLSeriesSummable b σ)
    (sa02 : AX06_SA02_LATE_DOMINANCE) :
    ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 → DirichletFiniteRelationFibers b σ K :=
  ax06_subspine_of_subaxioms K
    (ax06_sa01_of_series_summable hsum) sa02 (ax06_sa03_from_finsupp K)

end NumberTheory.FrontdoorSpecialisation2
