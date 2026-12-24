import Spine.BondDeletion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
namespace IsingMatching
theorem BERNOULLI_HAS_DERIV_NONNEG {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hf : Monotone f) :
    ∃ D : ℝ, 0 ≤ D ∧ HasDerivAt (bernoulliExpectation S f) D p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, le_rfl, ?_⟩
    have heq : bernoulliExpectation ∅ f = (fun _ : ℝ => f ∅) := by
      funext x
      exact BERNOULLI_EXPECTATION_EMPTY f x
    rw [heq]
    exact hasDerivAt_const p (f ∅)
  | @insert e S he ih =>
    let g : Finset E → ℝ := fun A => f (insert e A)
    have hg : Monotone g := by
      intro A B hAB
      exact hf (Finset.insert_subset_insert e hAB)
    obtain ⟨df,hdf,hDf⟩ := ih f hf
    obtain ⟨dg,hdg,hDg⟩ := ih g hg
    have hc : bernoulliExpectation S f p ≤ bernoulliExpectation S g p := by
      apply BERNOULLI_EXPECTATION_MONO S f g p hp
      intro A hA
      exact hf (Finset.subset_insert e A)
    refine ⟨(1-p)*df+p*dg+(bernoulliExpectation S g p-bernoulliExpectation S f p), ?_, ?_⟩
    · exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hdf)
        (mul_nonneg hp.1 hdg)) (sub_nonneg.mpr hc)
    · have hid := hasDerivAt_id p
      have hconst := hasDerivAt_const p (1 : ℝ)
      have hsub : HasDerivAt (fun x : ℝ => 1-x) (0-1) p := HasDerivAt.sub hconst hid
      have hl := HasDerivAt.mul hsub hDf
      have hr := HasDerivAt.mul hid hDg
      have heq : bernoulliExpectation (insert e S) f = fun x =>
          (1-x)*bernoulliExpectation S f x+x*bernoulliExpectation S g x := by
        funext x
        exact BERNOULLI_EXPECTATION_INSERT S e he f x
      rw [heq]
      convert HasDerivAt.add hl hr using 1 <;> first | rfl | (funext x; rfl) | (simp [id] <;> ring) | ring

theorem BOND_INDICATOR_MONOTONE (R : ℕ) : Monotone (bondIndicator R) := by
  classical
  intro A B hAB
  unfold bondIndicator
  by_cases ha : boundaryConnected R A
  · have hb := BOND_CONNECTIVITY_MONO R hAB ha
    simp [ha,hb]
  · by_cases hb : boundaryConnected R B <;> simp [ha,hb]

theorem BOND_DERIVATIVE_POS (R : ℕ) (hR : 0 < R) (p : ℝ)
    (hp : p ∈ Set.Ioo 0 1) : 0 < deriv (bondW R) p := by
  classical
  obtain ⟨A,e,hA,he,heA,hzero,hone⟩ := BOND_PIVOTAL_EXISTS R hR
  let S := (bondEdges R).erase e
  let f := bondIndicator R
  let g := fun B => f (insert e B)
  have hS : insert e S = bondEdges R := Finset.insert_erase he
  have heS : e ∉ S := by simp [S]
  have hAS : A ⊆ S := by
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,hA hx⟩
    intro h
    subst x
    exact heA hx
  have hf : Monotone f := BOND_INDICATOR_MONOTONE R
  have hg : Monotone g := by
    intro B C hBC
    exact hf (Finset.insert_subset_insert e hBC)
  have hpc : p ∈ Set.Icc 0 1 := ⟨hp.1.le,hp.2.le⟩
  obtain ⟨df,hdf,hDf⟩ := BERNOULLI_HAS_DERIV_NONNEG S f p hpc hf
  obtain ⟨dg,hdg,hDg⟩ := BERNOULLI_HAS_DERIV_NONNEG S g p hpc hg
  have hs : bernoulliExpectation S f p < bernoulliExpectation S g p := by
    apply BERNOULLI_EXPECTATION_STRICT S f g p hp
    · intro B hB
      exact hf (Finset.subset_insert e B)
    · refine ⟨A,hAS,?_⟩
      simp [f,g,bondIndicator,hzero,hone]
  have heq : bondW R = fun x =>
      (1-x)*bernoulliExpectation S f x+x*bernoulliExpectation S g x := by
    funext x
    rw [BOND_EXPECTATION_IDENTITY, ← hS]
    exact BERNOULLI_EXPECTATION_INSERT S e heS f x
  have hid := hasDerivAt_id p
  have hc := hasDerivAt_const p (1 : ℝ)
  have hsub : HasDerivAt (fun x : ℝ => 1-x) (0-1) p := HasDerivAt.sub hc hid
  have hl := HasDerivAt.mul hsub hDf
  have hr := HasDerivAt.mul hid hDg
  have hd : HasDerivAt (bondW R)
      ((1-p)*df+p*dg+(bernoulliExpectation S g p-bernoulliExpectation S f p)) p := by
    rw [heq]
    convert HasDerivAt.add hl hr using 1 <;> first | rfl | (funext x; rfl) | (simp [id] <;> ring) | ring
  rw [hd.deriv]
  exact add_pos_of_nonneg_of_pos (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hpc.2) hdf) (mul_nonneg hpc.1 hdg)) (sub_pos.mpr hs)
end IsingMatching


namespace IsingMatching
open scoped BigOperators

theorem PC31_EXPECTATION_SUB {E : Type*} [DecidableEq E]
    (S : Finset E) (f g : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (fun A => f A - g A) p =
      bernoulliExpectation S f p - bernoulliExpectation S g p := by
  unfold bernoulliExpectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  ring

theorem PC31_RUSSO_EXACT {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (p : ℝ) :
    HasDerivAt (bernoulliExpectation S f)
      (∑ e ∈ S, bernoulliExpectation (S.erase e)
        (fun A => f (insert e A) - f A) p) p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have heq : bernoulliExpectation ∅ f = (fun _ : ℝ => f ∅) := by
      funext x
      exact BERNOULLI_EXPECTATION_EMPTY f x
    rw [heq, Finset.sum_empty]
    exact hasDerivAt_const p (f ∅)
  | @insert a S ha ih =>
    let g : Finset E → ℝ := fun A => f (insert a A)
    have hf := ih f
    have hg := ih g
    have hid := hasDerivAt_id p
    have hc := hasDerivAt_const p (1 : ℝ)
    have hs : HasDerivAt (fun x : ℝ => 1-x) (0-1) p :=
      HasDerivAt.sub hc hid
    have hl := HasDerivAt.mul hs hf
    have hr := HasDerivAt.mul hid hg
    have heq : bernoulliExpectation (insert a S) f = fun x =>
        (1-x)*bernoulliExpectation S f x+x*bernoulliExpectation S g x := by
      funext x
      exact BERNOULLI_EXPECTATION_INSERT S a ha f x
    have hsum :
        (∑ e ∈ insert a S, bernoulliExpectation ((insert a S).erase e)
          (fun A => f (insert e A) - f A) p) =
        bernoulliExpectation S g p - bernoulliExpectation S f p +
        (1-p)*(∑ e ∈ S, bernoulliExpectation (S.erase e)
          (fun A => f (insert e A) - f A) p) +
        p*(∑ e ∈ S, bernoulliExpectation (S.erase e)
          (fun A => g (insert e A) - g A) p) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      rw [PC31_EXPECTATION_SUB]
      have hterms :
          (∑ e ∈ S, bernoulliExpectation ((insert a S).erase e)
            (fun A => f (insert e A) - f A) p) =
          (∑ e ∈ S, ((1-p)*bernoulliExpectation (S.erase e)
            (fun A => f (insert e A) - f A) p +
            p*bernoulliExpectation (S.erase e)
            (fun A => g (insert e A) - g A) p)) := by
        apply Finset.sum_congr rfl
        intro e he
        have hne : a ≠ e := fun h => ha (h ▸ he)
        have hae : a ∉ S.erase e := fun h => ha (Finset.mem_erase.mp h).2
        have hset : (insert a S).erase e = insert a (S.erase e) := by
          ext x
          simp [Finset.mem_erase, hne]
          aesop
        rw [hset, BERNOULLI_EXPECTATION_INSERT _ a hae]
        simp only [g, Finset.insert_comm a e]
      rw [hterms, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change bernoulliExpectation S g p - bernoulliExpectation S f p + _ = _
      ring
    rw [heq, hsum]
    convert HasDerivAt.add hl hr using 1 <;> first | rfl | (funext x; rfl) | (simp [id] <;> ring) | ring

end IsingMatching

namespace IsingMatching
open scoped BigOperators

noncomputable def pc31ClosedDifference {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (e : E) (A : Finset E) : ℝ :=
  if e ∈ A then 0 else f (insert e A) - f A

theorem PC31_CLOSED_DIFFERENCE_EXPECTATION {E : Type*} [DecidableEq E]
    (S : Finset E) (e : E) (he : e ∈ S)
    (f : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (pc31ClosedDifference f e) p =
      (1-p) * bernoulliExpectation (S.erase e)
        (fun A => f (insert e A) - f A) p := by
  classical
  conv_lhs => rw [← Finset.insert_erase he]
  rw [BERNOULLI_EXPECTATION_INSERT _ e (Finset.notMem_erase _ _)]
  have h₀ : bernoulliExpectation (S.erase e) (pc31ClosedDifference f e) p =
      bernoulliExpectation (S.erase e) (fun A => f (insert e A) - f A) p := by
    apply PC31_EXPECTATION_CONGR
    intro A hA
    have hn : e ∉ A := fun h => (Finset.notMem_erase e S) (hA h)
    simp [pc31ClosedDifference, hn]
  have h₁ : bernoulliExpectation (S.erase e)
      (fun A => pc31ClosedDifference f e (insert e A)) p = 0 := by
    unfold bernoulliExpectation
    simp [pc31ClosedDifference]
  rw [h₀, h₁]
  ring

theorem PC31_CLOSED_RUSSO {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (p : ℝ) :
    (1-p) * deriv (bernoulliExpectation S f) p =
      ∑ e ∈ S, bernoulliExpectation S (pc31ClosedDifference f e) p := by
  rw [(PC31_RUSSO_EXACT S f p).deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact (PC31_CLOSED_DIFFERENCE_EXPECTATION S e he f p).symm

end IsingMatching

namespace IsingMatching
open scoped BigOperators

theorem PC31_BOND_CLOSED_RUSSO (R : ℕ) (p : ℝ) :
    (1-p) * deriv (bondW R) p =
      ∑ e ∈ bondEdges R,
        bernoulliExpectation (bondEdges R) (fun A => bondEdgeDifference R A e) p := by
  classical
  have hw : bondW R = bernoulliExpectation (bondEdges R) (bondIndicator R) := by
    funext t
    exact BOND_EXPECTATION_IDENTITY R t
  rw [hw, PC31_CLOSED_RUSSO]
  apply Finset.sum_congr rfl
  intro e he
  apply PC31_EXPECTATION_CONGR
  intro A hA
  by_cases h : e ∈ A
  · simp [pc31ClosedDifference, bondEdgeDifference, h, Finset.insert_eq_of_mem h]
  · simp [pc31ClosedDifference, bondEdgeDifference, h]

theorem PC31_WEIGHTED_GP (R : ℕ)
    (J : Finset (Set (BondVertex R))) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K) :
    (∑ K ∈ J, bernoulliExpectation (bondEdges R)
      (pc31ClusterIndicator R K) p * pc31FiniteFlux R K p)
      ≤ p * (1-p) * deriv (bondW R) p := by
  calc
    _ ≤ p * ∑ e ∈ bondEdges R,
        bernoulliExpectation (bondEdges R) (fun A => bondEdgeDifference R A e) p :=
      PC31_FINITE_FLUX_AGGREGATION R J p hp hJ
    _ = _ := by rw [← PC31_BOND_CLOSED_RUSSO]; ring

end IsingMatching

namespace IsingMatching
open scoped BigOperators

theorem PC31_GP_UNIFORM_EXTRACTION (R : ℕ)
    (J : Finset (Set (BondVertex R))) (p c : ℝ)
    (hp : p ∈ Set.Icc 0 1)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K)
    (hc : ∀ K ∈ J, c ≤ pc31FiniteFlux R K p)
    (hm : (∑ K ∈ J, bernoulliExpectation (bondEdges R)
      (pc31ClusterIndicator R K) p) = 1 - bondW R p) :
    c * (1 - bondW R p) ≤ p * (1-p) * deriv (bondW R) p := by
  classical
  rw [← hm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (PC31_WEIGHTED_GP R J p hp hJ)
  intro K hK
  have hn : 0 ≤ bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p := by
    unfold bernoulliExpectation
    apply Finset.sum_nonneg
    intro A _
    have hi : 0 ≤ pc31ClusterIndicator R K A := by
      unfold pc31ClusterIndicator
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg hi (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.mpr hp.2) _)
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc K hK) hn

end IsingMatching

namespace IsingMatching
open scoped BigOperators

noncomputable def pc31CenterClusters (R : ℕ) : Finset (Set (BondVertex R)) := by
  classical
  exact Finset.univ.filter (fun K => IsingCriticality.boxCenter 3 R ∈ K ∧
    ∀ x ∈ K, ¬ IsingCriticality.OnBoxBoundary 3 R x)

theorem PC31_CENTER_CLUSTER_MARGINAL (R : ℕ) (p : ℝ) :
    (∑ K ∈ pc31CenterClusters R, bernoulliExpectation (bondEdges R)
      (pc31ClusterIndicator R K) p) = 1 - bondW R p := by
  classical
  rw [← PC31_EXPECTATION_SUM, BOND_EXPECTATION_IDENTITY,
    ← PC31_EXPECTATION_ONE (bondEdges R) p, ← PC31_EXPECTATION_SUB]
  apply PC31_EXPECTATION_CONGR
  intro A hA
  have hh := PC31_CLUSTER_EXCLUSIVE_SUM R A (pc31CenterClusters R) (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh]
  have hm : pc31BoundaryCluster R A ∈ pc31CenterClusters R ↔
      ¬ boundaryConnected R A := by
    constructor
    · intro h
      exact (PC31_CENTER_CLUSTER_IFF R A).mp (Finset.mem_filter.mp h).2.1
    · intro h
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (PC31_CENTER_CLUSTER_IFF R A).mpr h,
        fun x hx => PC31_CLUSTER_DISJOINT_BOUNDARY R A x hx⟩
  by_cases h : boundaryConnected R A
  · have hn : pc31BoundaryCluster R A ∉ pc31CenterClusters R := fun he => hm.mp he h
    simp [hn, bondIndicator, h]
  · have he := hm.mpr h
    simp [he, bondIndicator, h]

theorem PC31_GP_CENTER_FLUX (R : ℕ) (p c : ℝ)
    (hp : p ∈ Set.Icc 0 1)
    (hc : ∀ K ∈ pc31CenterClusters R, c ≤ pc31FiniteFlux R K p) :
    c * (1 - bondW R p) ≤ p * (1-p) * deriv (bondW R) p := by
  classical
  apply PC31_GP_UNIFORM_EXTRACTION R (pc31CenterClusters R) p c hp
  · intro K hK
    exact (Finset.mem_filter.mp hK).2.1
  · exact hc
  · exact PC31_CENTER_CLUSTER_MARGINAL R p

end IsingMatching
