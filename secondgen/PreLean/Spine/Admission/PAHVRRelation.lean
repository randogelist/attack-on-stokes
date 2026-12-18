import PreLean.Spine.Admission.PFunctional
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.Positivity

/-!
# Transverse polynomial relations

If the arithmetic coordinates are algebraically dependent, choose a nonzero
relation of least total degree. Over the rationals, every variable occurring in
this relation gives a nonzero formal partial of strictly smaller degree. Such
a partial cannot vanish at the arithmetic coordinates by minimality.
-/

namespace Secondgen.Admission

open MvPolynomial

theorem relation_zero_of_independent (h : AlgebraicIndependent ℚ zetaJet)
    {p : Poly} (hp : Relation p) : p = 0 :=
  h.eq_zero_of_aeval_eq_zero p ((relation_iff_eval_eq_zero p).mp hp)

private theorem partial_degree_drop {p : Poly} {i : Index} (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hne : pderiv i p ≠ 0 := by
    apply MvPolynomial.support_nonempty.mp
    refine ⟨d - Finsupp.single i 1, MvPolynomial.mem_support_iff.mpr ?_⟩
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hdi)]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd) (by positivity)
  refine ⟨hne, ?_⟩
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hne)
    (fun m => m.sum fun _ e => e)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hmem : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hd' := le_totalDegree hmem
  change (m + Finsupp.single i 1).degree ≤ p.totalDegree at hd'
  rw [map_add, Finsupp.degree_single] at hd'
  change (pderiv i p).totalDegree = m.degree at he
  rw [he]
  exact hd'

/-- Every variable in the chosen minimal relation has a nonzero evaluated partial. -/
theorem exists_minimal_transverse_relation (h : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∃ p : Poly, Relation p ∧ p ≠ 0 ∧
      (∀ q : Poly, Relation q → q ≠ 0 → p.totalDegree ≤ q.totalDegree) ∧
      p.vars.Nonempty ∧ ∀ i ∈ p.vars, gradient p i ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ p : Poly, Relation p ∧ p ≠ 0 ∧ p.totalDegree = n := by
    by_contra hn
    apply h
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hne
    exact hn ⟨p.totalDegree, p, (relation_iff_eval_eq_zero p).mpr hp, hne, rfl⟩
  obtain ⟨p, hp, hne, hd⟩ := Nat.find_spec hex
  have hmin (q : Poly) (hq : Relation q) (hqne : q ≠ 0) : p.totalDegree ≤ q.totalDegree := by
    rw [hd]
    exact Nat.find_min' hex ⟨q, hq, hqne, rfl⟩
  refine ⟨p, hp, hne, hmin, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hv : aeval zetaJet p = 0 := (relation_iff_eval_eq_zero p).mp hp
    rw [hc, aeval_C] at hv
    have h0 : coeff 0 p = 0 :=
      (algebraMap ℚ ℂ).injective (hv.trans (map_zero (algebraMap ℚ ℂ)).symm)
    exact hne (hc.trans (by rw [h0, map_zero]))
  · intro i hi hg
    obtain ⟨hn, hlt⟩ := partial_degree_drop hi
    exact hlt.not_ge (hmin (pderiv i p) ((relation_iff_eval_eq_zero _).mpr hg) hn)

/-- Algebraic dependence produces a finite relation with a nonzero gradient. -/
theorem exists_transverse_relation (h : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∃ (I : Finset Index) (p : Poly), FiniteRelation I p ∧ ∃ i ∈ I, gradient p i ≠ 0 := by
  obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation h
  exact ⟨p.vars, p, ⟨hp, fun _ hj => pderiv_eq_zero_of_notMem_vars hj⟩, i, hi, hg i hi⟩

end Secondgen.Admission
