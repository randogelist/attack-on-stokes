import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_04.CountableLevelSchedule
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.supplication_01.PolynomialCountability
import Mathlib.Algebra.MvPolynomial.Variables

/-! CS04: enumerate all nonzero finite-block polynomials and recover full
algebraic independence from injective finite-tuple avoidance. Prepared only. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open Set Function Topology TopologicalSpace
universe u

/-- Positive-arity, nonzero polynomial relations; the dependent sum permits
all finite numbers of distinct parameter blocks. -/
def RCPolynomialRelation (K : Type u) [Field K] :=
  Σ n : ℕ, {p : MvPolynomial (Fin (n+1) × DirichletLIndex) K // p ≠ 0}

theorem cs04_block_polynomial_countable (K : Type u) [Field K] [Countable K]
    (n : ℕ) : Countable (MvPolynomial (Fin n × DirichletLIndex) K) := by
  let f : MvPolynomial (Fin n × DirichletLIndex) K →
      (((Fin n × DirichletLIndex) →₀ ℕ) →₀ K) := AddMonoidAlgebra.coeff
  have hf : Injective f := AddMonoidAlgebra.coeff_injective
  exact hf.countable

theorem cs04_polynomial_relations_countable (K : Type u) [Field K] [Countable K] :
    Countable (RCPolynomialRelation K) := by
  letI (n : ℕ) : Countable (MvPolynomial (Fin (n+1) × DirichletLIndex) K) :=
    cs04_block_polynomial_countable K (n+1)
  unfold RCPolynomialRelation
  infer_instance

theorem cs04_polynomial_schedule (K : Type u) [Field K] [Countable K] :
    ∃ r : ℕ → RCPolynomialRelation K, Surjective r := by
  letI : Countable (RCPolynomialRelation K) := cs04_polynomial_relations_countable K
  letI : Nonempty (RCPolynomialRelation K) := ⟨⟨0,⟨1,one_ne_zero⟩⟩⟩
  exact exists_surjective_nat (RCPolynomialRelation K)

def cs04_closed_relation (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (Q : Set ℝ)
    (hND : RCBlockNowhereDense K F Q) (r : RCPolynomialRelation K) :
    RCClosedRelation Q where
  arity := r.1 + 1
  bad := rcBlockZeroSet K F Q (r.1+1) r.2.val
  closed := (hND _ (Nat.succ_pos _) _ r.2.property).1
  emptyInterior := (hND _ (Nat.succ_pos _) _ r.2.property).2

/-- The actual target is indexed independence on P × DirichletLIndex.
A finite polynomial may mention many weights at the same parameter, so
group variables by the first coordinate, not by individual variable. -/
theorem cs04_independent_of_finite_block_avoidance
    (K : Type u) [Field K] [Algebra K ℂ] (F : ℝ → DirichletLIndex → ℂ)
    {P Q : Set ℝ} (hPQ : P ⊆ Q) (hne : P.Nonempty)
    (havoid : ∀ n : ℕ, 0 < n →
      ∀ p : MvPolynomial (Fin n × DirichletLIndex) K, p ≠ 0 →
      ∀ t : Fin n → Q, Injective t → (∀ i, (t i).val ∈ P) →
        rcBlockEval K F p t ≠ 0) :
    AlgebraicIndependent K (rcFamily F P) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hEval
  by_contra hp
  let x0 : P := ⟨hne.some,hne.some_mem⟩
  let A : Finset P := insert x0 (p.vars.image Prod.fst)
  let e : A ≃ Fin A.card := A.equivFin
  let x : Fin A.card → P := fun i => (e.symm i).val
  have hx : Injective x := Subtype.val_injective.comp e.symm.injective
  let t : Fin A.card → Q := fun i => ⟨(x i).val,hPQ (x i).property⟩
  have ht : Injective t := by
    intro i j hij
    apply hx
    apply Subtype.ext
    exact congrArg (fun z : Q => z.val) hij
  let v : Fin A.card × DirichletLIndex → P × DirichletLIndex :=
    fun a => (x a.1,a.2)
  have hv : Injective v := by
    intro a b hab
    apply Prod.ext
    · exact hx (congrArg Prod.fst hab)
    · exact congrArg (fun z : P × DirichletLIndex => z.2) hab
  have hcover : (p.vars : Set (P × DirichletLIndex)) ⊆ range v := by
    intro a ha
    have hA : a.1 ∈ A :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst ha)
    let i := e ⟨a.1,hA⟩
    refine ⟨(i,a.2), ?_⟩
    apply Prod.ext
    · change (e.symm (e ⟨a.1,hA⟩)).val = a.1
      rw [e.symm_apply_apply]
    · rfl
  obtain ⟨q,hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p v hv hcover
  have hq0 : q ≠ 0 := by
    intro h
    apply hp
    rw [← hq,h,map_zero]
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x0,Finset.mem_insert_self _ _⟩
  have hqt : rcBlockEval K F q t = 0 := by
    rw [← hq,MvPolynomial.aeval_rename] at hEval
    exact hEval
  exact (havoid A.card hpos q hq0 t ht (fun i => (x i).property)) hqt

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
