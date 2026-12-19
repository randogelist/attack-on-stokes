import OZDI_asym.FixedOrderZero.Numerical
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max

/-!
# One numerical shift versus one polynomial at a time

If a tail is dependent, translating the variables of one relation
and taking a finite product gives one nonzero polynomial vanishing at
every earlier site. This identifies the exact uniformity needed to go
from finite zero sets to an independent tail of numerical constants.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

private theorem translate_ne {p : MvPolynomial ℕ ℚ} (hp : p ≠ 0) (a : ℕ) :
    MvPolynomial.rename (fun k : ℕ => a + k) p ≠ 0 := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => a + k) := fun _ _ he => Nat.add_left_cancel he
  exact hp (MvPolynomial.rename_injective _ hinj (h.trans (map_zero _).symm))

theorem independent_later {r s : ℕ} (hrs : r ≤ s)
    (h : AlgebraicIndependent ℚ (numbers r)) :
    AlgebraicIndependent ℚ (numbers s) := by
  apply (independent_iff_test_nonzero s).mpr
  intro p hp
  have hn := (independent_iff_test_nonzero r).mp h _ (translate_ne hp (s - r))
  rwa [test_translate, Nat.add_sub_of_le hrs] at hn

/-- Dependence at r gives one common polynomial for the entire prefix. -/
theorem prefix_witness (r : ℕ) (h : ¬ AlgebraicIndependent ℚ (numbers r)) :
    ∃ p : MvPolynomial ℕ ℚ, p ≠ 0 ∧ ∀ s ≤ r, test p s = 0 := by
  classical
  rw [independent_iff_test_nonzero] at h
  obtain ⟨p, h⟩ := not_forall.mp h
  obtain ⟨hp, hz⟩ := _root_.not_imp.mp h
  have hz : test p r = 0 := not_not.mp hz
  let f (s : ℕ) := MvPolynomial.rename (fun k : ℕ => r - s + k) p
  refine ⟨∏ s ∈ Finset.range (r + 1), f s,
    Finset.prod_ne_zero_iff.mpr (fun s _ => translate_ne hp (r - s)), ?_⟩
  intro s hs
  unfold test
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
  change test (MvPolynomial.rename (fun k : ℕ => r - s + k) p) s = 0
  rw [test_translate, Nat.add_sub_of_le hs, hz]

/-- Every fixed polynomial has finitely many zeros by test_finite.
Here the same bound must apply to all polynomials, with no restriction
on their coefficients, degrees or numbers of variables. -/
def UniformZeroBound (b : ℕ) : Prop :=
  ∀ p : MvPolynomial ℕ ℚ, p ≠ 0 → ∀ S : Finset ℕ,
    (∀ s ∈ S, test p s = 0) → S.card ≤ b

/-- At the precise index b, the bound b is necessary and sufficient. -/
theorem numerical_iff_uniform (b : ℕ) :
    AlgebraicIndependent ℚ (numbers b) ↔ UniformZeroBound b := by
  constructor
  · intro h p hp S hS
    have hs : S ⊆ Finset.range b := by
      intro s hmem
      apply Finset.mem_range.mpr
      exact lt_of_not_ge fun hbs =>
        (independent_iff_test_nonzero s).mp (independent_later hbs h) p hp (hS s hmem)
    exact (Finset.card_le_card hs).trans_eq (Finset.card_range b)
  · intro h
    by_contra hb
    obtain ⟨p, hp, hz⟩ := prefix_witness b hb
    have hi := h p hp (Finset.range (b + 1)) fun s hs =>
      hz s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    rw [Finset.card_range] at hi
    omega

/-- A relation at a dependent shift can be chosen to disappear permanently
at the very next shift. Translate any relation back from its last zero. -/
theorem last_zero_at (r : ℕ) (h : ¬ AlgebraicIndependent ℚ (numbers r)) :
    ∃ p : MvPolynomial ℕ ℚ, p ≠ 0 ∧ test p r = 0 ∧ ∀ s > r, test p s ≠ 0 := by
  classical
  obtain ⟨p, hp, hz⟩ := prefix_witness r h
  let S := (test_finite hp).toFinset
  have hmem (i : ℕ) : i ∈ S ↔ test p i = 0 := Set.Finite.mem_toFinset _
  have hn : S.Nonempty := ⟨r, (hmem r).mpr (hz r le_rfl)⟩
  let a := S.max' hn
  have hra : r ≤ a := S.le_max' r ((hmem r).mpr (hz r le_rfl))
  refine ⟨_, translate_ne hp (a - r), ?_, ?_⟩
  · rw [test_translate, Nat.add_sub_of_le hra]
    exact (hmem a).mp (S.max'_mem hn)
  · intro s hs
    rw [test_translate]
    intro he
    have hle : s + (a - r) ≤ a := S.le_max' _ ((hmem _).mpr he)
    omega

theorem numerical_iff_return (r : ℕ) :
    AlgebraicIndependent ℚ (numbers r) ↔
      ∀ p : MvPolynomial ℕ ℚ, p ≠ 0 → test p r = 0 → ∃ s > r, test p s = 0 := by
  constructor
  · intro h p hp he
    exact ((independent_iff_test_nonzero r).mp h p hp he).elim
  · intro h
    by_contra hr
    obtain ⟨p, hp, hz, hlast⟩ := last_zero_at r hr
    obtain ⟨s, hs, he⟩ := h p hp hz
    exact hlast s hs he

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
