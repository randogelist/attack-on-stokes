import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_06.PerfectFusion
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# CS08 full-carrier generic fusion adapter

This source reuses the existing CS04 countable-relation fusion engine.
The enhanced coordinate family and its analytical nowhere-dense theorem
are explicit inputs. No axiom or hidden project assumption is introduced.

Prepared source candidate. Native compilation and kernel verification
remain separate evidence gates.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open Set Function Topology TopologicalSpace

universe u

/-- FDSP2 enhanced coordinate labels: character/odd-weight, s-jet order,
and deformation-variable jet order. -/
abbrev CS08Index :=
  DirichletLIndex × ℕ × ℕ

instance cs08IndexCountable : Countable CS08Index := by
  infer_instance

/-- Evaluation of a finite polynomial relation on a finite tuple of
points in the full FRONTDOOR carrier. -/
def cs08BlockEval (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    {n : ℕ}
    (p : MvPolynomial (Fin n × CS08Index) K)
    (t : Fin n → {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ}) : ℂ :=
  MvPolynomial.aeval
    (fun a : Fin n × CS08Index => F (t a.1).val a.2) p

/-- Polynomial-relation zero set on a finite product of the full carrier. -/
/-- The CS08 family on a parameter subset, indexed by parameter and
enhanced coordinate. -/
def cs08Family (F : ℝ → CS08Index → ℂ) (P : Set ℝ)
    (a : P × CS08Index) : ℂ :=
  F a.1.val a.2

def cs08BlockZeroSet (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ) (n : ℕ)
    (p : MvPolynomial (Fin n × CS08Index) K) :
    Set (Fin n → {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ}) :=
  {t | cs08BlockEval K F b σ p t = 0}

/-- The exact analytical provider required by the generic fusion engine.
Closedness follows from coordinate continuity; empty interior is the
finite-product binary-unisolvence theorem. -/
def CS08FullCarrierNowhereDense
    (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ p : MvPolynomial (Fin n × CS08Index) K, p ≠ 0 →
      IsClosed (cs08BlockZeroSet K F b σ n p) ∧
        interior (cs08BlockZeroSet K F b σ n p) = ∅

/-- All positive-arity nonzero polynomial relations over the enhanced
countable index. -/
def CS08PolynomialRelation (K : Type u) [Field K] :=
  Σ n : ℕ,
    {p : MvPolynomial (Fin (n + 1) × CS08Index) K // p ≠ 0}

theorem cs08_block_polynomial_countable
    (K : Type u) [Field K] [Countable K] (n : ℕ) :
    Countable (MvPolynomial (Fin n × CS08Index) K) := by
  let f : MvPolynomial (Fin n × CS08Index) K →
      (((Fin n × CS08Index) →₀ ℕ) →₀ K) := AddMonoidAlgebra.coeff
  have hf : Function.Injective f := AddMonoidAlgebra.coeff_injective
  exact hf.countable

theorem cs08_polynomial_relations_countable
    (K : Type u) [Field K] [Countable K] :
    Countable (CS08PolynomialRelation K) := by
  letI (n : ℕ) :
      Countable (MvPolynomial (Fin (n + 1) × CS08Index) K) :=
    cs08_block_polynomial_countable K (n + 1)
  unfold CS08PolynomialRelation
  infer_instance

theorem cs08_polynomial_schedule
    (K : Type u) [Field K] [Countable K] :
    ∃ r : ℕ → CS08PolynomialRelation K, Function.Surjective r := by
  letI : Countable (CS08PolynomialRelation K) :=
    cs08_polynomial_relations_countable K
  letI : Nonempty (CS08PolynomialRelation K) :=
    ⟨⟨0, ⟨1, one_ne_zero⟩⟩⟩
  exact exists_surjective_nat (CS08PolynomialRelation K)

/-- A fixed countable enumeration of all enhanced polynomial relations. -/
noncomputable def cs08Schedule
    (K : Type u) [Field K] [Countable K] :
    ℕ → CS08PolynomialRelation K :=
  Classical.choose (cs08_polynomial_schedule K)

theorem cs08Schedule_surjective
    (K : Type u) [Field K] [Countable K] :
    Function.Surjective (cs08Schedule K) :=
  Classical.choose_spec (cs08_polynomial_schedule K)

/-- Convert one enhanced polynomial relation into the relation record
consumed by the existing CS04 generic fusion engine. -/
def cs08ClosedRelation
    (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    (hND : CS08FullCarrierNowhereDense K F b σ)
    (r : CS08PolynomialRelation K) :
    RCClosedRelation {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} where
  arity := r.1 + 1
  bad := cs08BlockZeroSet K F b σ (r.1 + 1) r.2.1
  closed := (hND (r.1 + 1) (Nat.succ_pos _) r.2.1 r.2.2).1
  emptyInterior := (hND (r.1 + 1) (Nat.succ_pos _) r.2.1 r.2.2).2

/-- Conditional CS08 fusion theorem.

Inputs are precisely:
* nonemptiness and the no-isolated-open-patch property of H(b,σ);
* the analytical CS08 closed-nowhere-dense provider.

The output is a Cantor embedding into H(b,σ) avoiding every finite
polynomial relation on every tuple of distinct branches. -/
theorem cs08_full_carrier_fusion
    (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    (hX : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ})
    (htwo : ∀ U : Set {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ},
      IsOpen U → U.Nonempty → U.Nontrivial)
    (hND : CS08FullCarrierNowhereDense K F b σ) :
    ∃ g : (ℕ → Bool) → {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ},
      Continuous g ∧ Function.Injective g ∧
      (∀ k : ℕ, ∀ x : Fin
          (cs08ClosedRelation K F b σ hND (cs08Schedule K k)).arity →
          (ℕ → Bool), Function.Injective x →
          (fun a => g (x a)) ∉
            (cs08ClosedRelation K F b σ hND (cs08Schedule K k)).bad) := by
  classical
  letI : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} := hX
  let R (k : ℕ) : RCClosedRelation
      {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} :=
    cs08ClosedRelation K F b σ hND (cs08Schedule K k)
  obtain ⟨g, hg, hi, ha⟩ := cs04_countable_fusion htwo R
  refine ⟨g, hg, hi, ?_⟩
  intro k x hx
  simpa only [R] using ha k x hx

/-- Recover algebraic independence from finite-block relation
avoidance for an arbitrary countable enhanced index. -/
theorem cs08_independent_of_finite_block_avoidance
    (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    {P Q : Set ℝ} (hPQ : P ⊆ Q) (hne : P.Nonempty)
    (havoid : ∀ n : ℕ, 0 < n →
      ∀ p : MvPolynomial (Fin n × CS08Index) K, p ≠ 0 →
      ∀ t : Fin n → {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ},
        Function.Injective t →
        (∀ i, (t i).val ∈ P) →
        cs08BlockEval K F b σ p t ≠ 0) :
    AlgebraicIndependent K (cs08Family F P) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p hEval
  by_contra hp
  let x0 : P := ⟨hne.some, hne.some_mem⟩
  let A : Finset P := insert x0 (p.vars.image Prod.fst)
  let e : A ≃ Fin A.card := A.equivFin
  let x : Fin A.card → P := fun i => (e.symm i).val
  have hx : Function.Injective x :=
    Subtype.val_injective.comp e.symm.injective
  let t : Fin A.card →
      {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} :=
    fun i => ⟨(x i).val, hPQ (x i).property⟩
  have ht : Function.Injective t := by
    intro i j hij
    apply hx
    apply Subtype.ext
    exact congrArg (fun z =>
      (z : {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ}).val) hij
  let v : Fin A.card × CS08Index → P × CS08Index :=
    fun a => (x a.1, a.2)
  have hv : Function.Injective v := by
    intro a b hab
    apply Prod.ext
    · exact hx (congrArg Prod.fst hab)
    · exact congrArg Prod.snd hab
  have hcover : (p.vars : Set (P × CS08Index)) ⊆ Set.range v := by
    intro a ha
    have hA : a.1 ∈ A :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst ha)
    let i := e ⟨a.1, hA⟩
    refine ⟨(i, a.2), ?_⟩
    apply Prod.ext
    · change (e.symm (e ⟨a.1, hA⟩)).val = a.1
      rw [e.symm_apply_apply]
    · rfl
  obtain ⟨q, hq⟩ :=
    MvPolynomial.exists_rename_eq_of_vars_subset_range p v hv hcover
  have hq0 : q ≠ 0 := by
    intro hqz
    apply hp
    rw [← hq, hqz, map_zero]
  have hpos : 0 < A.card :=
    Finset.card_pos.mpr ⟨x0, Finset.mem_insert_self _ _⟩
  have hqt : cs08BlockEval K F b σ q t = 0 := by
    rw [← hq, MvPolynomial.aeval_rename] at hEval
    exact hEval
  exact (havoid A.card hpos q hq0 t ht
    (fun i => (x i).property)) hqt

/-- The fusion output gives a compact perfect subset of the full carrier
with cardinality continuum. Relation avoidance is retained as a witness. -/
theorem cs08_full_carrier_perfect_copy
    (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    (hX : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ})
    (htwo : ∀ U : Set {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ},
      IsOpen U → U.Nonempty → U.Nontrivial)
    (hND : CS08FullCarrierNowhereDense K F b σ) :
    ∃ P : Set ℝ, P ⊆ NumberTheory.Frontdoor.H b σ ∧
      RCCantorCopy P := by
  classical
  letI : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} := hX
  obtain ⟨g, hg, hi, _⟩ := cs08_full_carrier_fusion K F b σ hX htwo hND
  let f : (ℕ → Bool) → ℝ := fun x => (g x).val
  have hf : Continuous f := continuous_subtype_val.comp hg
  have hfi : Function.Injective f := Subtype.val_injective.comp hi
  refine ⟨Set.range f, ?_, cs04_cantorCopy_range f hf hfi⟩
  rintro y ⟨x, rfl⟩
  exact (g x).property


/-- Full conditional CS08 endpoint: the analytic nowhere-dense provider
plus the existing generic CS04 fusion core yield a perfect parameter set
whose entire enhanced family is algebraically independent. -/
theorem cs08_full_carrier_perfect_independence
    (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (F : ℝ → CS08Index → ℂ) (b : ℕ) (σ : ℝ)
    (hX : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ})
    (htwo : ∀ U : Set {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ},
      IsOpen U → U.Nonempty → U.Nontrivial)
    (hND : CS08FullCarrierNowhereDense K F b σ) :
    ∃ P : Set ℝ, P ⊆ NumberTheory.Frontdoor.H b σ ∧
      RCCantorCopy P ∧
      AlgebraicIndependent K (cs08Family F P) := by
  classical
  letI : Nonempty {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} := hX
  obtain ⟨r, hr⟩ := cs08_polynomial_schedule K
  let Q : Set ℝ := NumberTheory.Frontdoor.H b σ
  let R (k : ℕ) : RCClosedRelation
      {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ} :=
    cs08ClosedRelation K F b σ hND (r k)
  obtain ⟨g, hg, hi, ha⟩ := cs04_countable_fusion htwo R
  let f : (ℕ → Bool) → ℝ := fun x => (g x).val
  have hf : Continuous f := continuous_subtype_val.comp hg
  have hfi : Function.Injective f := Subtype.val_injective.comp hi
  let P : Set ℝ := Set.range f
  have hPQ : P ⊆ Q := by
    rintro y ⟨x, rfl⟩
    exact (g x).property
  have hP : RCCantorCopy P := cs04_cantorCopy_range f hf hfi
  refine ⟨P, hPQ, hP, ?_⟩
  apply cs08_independent_of_finite_block_avoidance K F b σ hPQ
    (cs04_cantor_nonempty hP)
  intro n hn p hp t ht htP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨k, hk⟩ := hr ⟨m, ⟨p, hp⟩⟩
  have hrel : R k = cs08ClosedRelation K F b σ hND ⟨m, ⟨p, hp⟩⟩ := by
    dsimp [R]
    rw [hk]
  have hpre (i : Fin (m + 1)) : ∃ x : ℕ → Bool, g x = t i := by
    obtain ⟨x, hx⟩ := htP i
    exact ⟨x, Subtype.ext hx⟩
  choose x hx using hpre
  have hxi : Function.Injective x := by
    intro a b hab
    apply ht
    rw [← hx a, ← hx b, hab]
  have h := ha k
  rw [hrel] at h
  have hbad := h x hxi
  have heq : (fun a => g (x a)) = t := funext hx
  rw [heq] at hbad
  exact hbad


end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
