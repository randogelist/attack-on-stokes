import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.ConditionalDirichletEnergy

/-!
# Finite character energy and the matching-set selection obstruction

The finite character average is exact for distinct unit residues.
A matching subset is not automatically distributed like the full family.

This module supplies a quantitative sufficient mass condition for selecting
one low-energy matching character and a necessary lower bound when all
matching characters are close to a prescribed target packet.

No conductor-uniform estimate, finite-prime phase-density asymptotic,
automorphic Euler readout, or all-height cancellation is asserted here.
-/

def packet {I : Type*} (q : ℕ) (S : Finset I)
    (e : I → ZMod q) (u : I → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ i ∈ S, u i * χ (e i)

/-- The literal character kernel on distinct unit residues. -/
theorem characterGram
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j)
    (i j : I) (hi : i ∈ S) (hj : j ∈ S) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (e i)) * χ (e j)) =
      if i = j then (q.totient : ℂ) else 0 := by
  simp_rw [MulChar.star_apply', MulChar.inv_apply']
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hunit i hi)]
  by_cases h : i = j
  · subst j
    simp
  · have he : e i ≠ e j := fun heq => h (hinj i hi j hj heq)
    simp [h, he]

/-- Full finite Parseval by actual Dirichlet character orthogonality. -/
theorem DIRICHLET_PACKET_PARSEVAL_COMPLEX
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    (∑ χ : DirichletCharacter ℂ q,
      star (packet q S e u χ) * packet q S e u χ) =
      (q.totient : ℂ) * ∑ i ∈ S, star (u i) * u i := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ S, ∑ j ∈ S,
        (star (u i) * u j) * (star (χ (e i)) * χ (e j)) := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold packet
      have hs : star (∑ i ∈ S, u i * χ (e i)) =
          ∑ i ∈ S, star (u i * χ (e i)) :=
        map_sum (starRingEnd ℂ) _ _
      rw [hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    _ = ∑ i ∈ S, ∑ j ∈ S, (star (u i) * u j) *
        (∑ χ : DirichletCharacter ℂ q, star (χ (e i)) * χ (e j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = (q.totient : ℂ) * ∑ i ∈ S, star (u i) * u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · rw [characterGram q S e hunit hinj i i hi hi, if_pos rfl]
        ring
      · intro j hj hji
        rw [characterGram q S e hunit hinj i j hi hj, if_neg (Ne.symm hji),
          mul_zero]
      · intro h
        exact (h hi).elim

theorem DIRICHLET_PACKET_PARSEVAL
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    (∑ χ : DirichletCharacter ℂ q, ‖packet q S e u χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.star_def, Complex.conj_mul'] using
    DIRICHLET_PACKET_PARSEVAL_COMPLEX q S e u hunit hinj

/-- Natural-number packet below a prime modulus: no residue aliasing. -/
theorem DIRICHLET_NATURAL_PACKET_PARSEVAL
    (q : ℕ) [NeZero q] [Fact q.Prime]
    (S : Finset ℕ) (u : ℕ → ℂ)
    (hS : ∀ i ∈ S, 0 < i ∧ i < q) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖packet q S (fun i => (i : ZMod q)) u χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
  apply DIRICHLET_PACKET_PARSEVAL
  · intro i hi
    obtain ⟨hip, hiq⟩ := hS i hi
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hv := congrArg (fun x : ZMod q => x.val) he
    have hz : i = 0 := by
      simpa only [ZMod.val_natCast_of_lt hiq, ZMod.val_zero] using hv
    exact (Nat.ne_of_gt hip) hz
  · intro i hi j hj he
    have hv := congrArg (fun x : ZMod q => x.val) he
    simpa only [ZMod.val_natCast_of_lt (hS i hi).2,
      ZMod.val_natCast_of_lt (hS j hj).2] using hv

/-- An energy budget smaller than matching mass times threshold supplies
one matching sample with energy strictly below the threshold. -/
theorem MATCHED_SAMPLE_OF_ENERGY_BUDGET
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : Finset I) (E : I → ℝ) (B : ℝ)
    (hE : ∀ i, 0 ≤ E i)
    (hbudget : (∑ i : I, E i) < (M.card : ℝ) * B) :
    ∃ i ∈ M, E i < B := by
  by_contra hn
  have hfloor : ∀ i ∈ M, B ≤ E i := by
    intro i hi
    exact le_of_not_gt (fun h => hn ⟨i, hi, h⟩)
  have hsum : (M.card : ℝ) * B ≤ ∑ i ∈ M, E i := by
    calc
      _ = ∑ _i ∈ M, B := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hfloor
  have hfull : (∑ i ∈ M, E i) ≤ ∑ i : I, E i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
      (fun i _ _ => hE i)
  exact (not_lt_of_ge (hsum.trans hfull)) hbudget

/-- The arithmetic Parseval budget selects a good character inside a
prescribed matching set, but only when that set has sufficient mass. -/
theorem MATCHED_DIRICHLET_PACKET_OF_MASS_BUDGET
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j)
    (M : Finset (DirichletCharacter ℂ q)) (B : ℝ) (hB : 0 < B)
    (hmass : (q.totient : ℝ) * (∑ i ∈ S, ‖u i‖ ^ 2) <
      (M.card : ℝ) * B ^ 2) :
    ∃ χ ∈ M, ‖packet q S e u χ‖ < B := by
  have hbudget :
      (∑ χ : DirichletCharacter ℂ q, ‖packet q S e u χ‖ ^ 2) <
        (M.card : ℝ) * B ^ 2 := by
    rw [DIRICHLET_PACKET_PARSEVAL q S e u hunit hinj]
    exact hmass
  obtain ⟨χ, hχ, hgood⟩ := MATCHED_SAMPLE_OF_ENERGY_BUDGET
    M (fun χ => ‖packet q S e u χ‖ ^ 2) (B ^ 2)
    (fun χ => sq_nonneg _) hbudget
  refine ⟨χ, hχ, ?_⟩
  by_contra hn
  have hle : B ≤ ‖packet q S e u χ‖ := le_of_not_gt hn
  exact (not_lt_of_ge (pow_le_pow_left₀ hB.le hle 2)) hgood

/-- If every matching sample is close to a prescribed target, the
conditional energy must pay for that target's deterministic bias. -/
theorem MATCHING_SET_FORCES_ENERGY_FLOOR
    {I : Type*} [DecidableEq I]
    (M : Finset I) (F : I → ℂ) (z : ℂ) (ε : ℝ)
    (hclose : ∀ i ∈ M, ‖F i - z‖ ≤ ε) :
    (M.card : ℝ) * (max (‖z‖ - ε) 0) ^ 2 ≤
      ∑ i ∈ M, ‖F i‖ ^ 2 := by
  have hfloor : ∀ i ∈ M, max (‖z‖ - ε) 0 ≤ ‖F i‖ := by
    intro i hi
    have ht := norm_le_norm_sub_add z (F i)
    rw [norm_sub_rev] at ht
    exact max_le (by linarith [hclose i hi]) (norm_nonneg _)
  calc
    _ = ∑ _i ∈ M, (max (‖z‖ - ε) 0) ^ 2 := by
      simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      pow_le_pow_left₀ (le_max_right _ _) (hfloor i hi) 2)

/-- The deterministic matching bias is constrained by the exact global
Dirichlet character energy. This is a necessary condition, not a way
to infer small target energy from a tiny matching set. -/
theorem MATCHING_TARGET_ENERGY_FLOOR_LE_DIRICHLET_PARSEVAL
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j)
    (M : Finset (DirichletCharacter ℂ q)) (z : ℂ) (ε : ℝ)
    (hclose : ∀ χ ∈ M, ‖packet q S e u χ - z‖ ≤ ε) :
    (M.card : ℝ) * (max (‖z‖ - ε) 0) ^ 2 ≤
      (q.totient : ℝ) * ∑ i ∈ S, ‖u i‖ ^ 2 := by
  have hfloor := MATCHING_SET_FORCES_ENERGY_FLOOR
    M (packet q S e u) z ε hclose
  have hsub :
      (∑ χ ∈ M, ‖packet q S e u χ‖ ^ 2) ≤
        ∑ χ : DirichletCharacter ℂ q, ‖packet q S e u χ‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
      (fun χ _ _ => sq_nonneg _)
  exact hfloor.trans (hsub.trans_eq
    (DIRICHLET_PACKET_PARSEVAL q S e u hunit hinj))

/-- One scalar energy test can enforce any finite collection of
normalized tests simultaneously. -/
theorem MATCHED_SIMULTANEOUS_TESTS_OF_ENERGY_BUDGET
    {I J : Type*} [Fintype I] [DecidableEq I]
    (M : Finset I) (W : Finset J) (E : I → J → ℝ)
    (hE : ∀ i j, 0 ≤ E i j)
    (hbudget : (∑ i : I, ∑ j ∈ W, E i j) < (M.card : ℝ)) :
    ∃ i ∈ M, ∀ j ∈ W, E i j < 1 := by
  have hbudget' :
      (∑ i : I, ∑ j ∈ W, E i j) < (M.card : ℝ) * 1 := by
    simpa only [mul_one] using hbudget
  obtain ⟨i, hi, hgood⟩ := MATCHED_SAMPLE_OF_ENERGY_BUDGET
    M (fun i => ∑ j ∈ W, E i j) 1
    (fun i => Finset.sum_nonneg (fun j _ => hE i j)) hbudget'
  exact ⟨i, hi, fun j hj =>
    lt_of_le_of_lt (Finset.single_le_sum (fun k _ => hE i k) hj) hgood⟩

end MasterPackage.ConditionalDirichletEnergy

#print axioms MasterPackage.ConditionalDirichletEnergy.DIRICHLET_NATURAL_PACKET_PARSEVAL
#print axioms MasterPackage.ConditionalDirichletEnergy.MATCHED_DIRICHLET_PACKET_OF_MASS_BUDGET
#print axioms MasterPackage.ConditionalDirichletEnergy.MATCHING_TARGET_ENERGY_FLOOR_LE_DIRICHLET_PARSEVAL
#print axioms MasterPackage.ConditionalDirichletEnergy.MATCHED_SIMULTANEOUS_TESTS_OF_ENERGY_BUDGET
