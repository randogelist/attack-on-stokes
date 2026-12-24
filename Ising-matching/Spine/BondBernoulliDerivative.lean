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
