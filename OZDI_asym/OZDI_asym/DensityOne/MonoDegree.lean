import OZDI_asym.DensityOne.Monomials
import OZDI_asym.DensityOne.JetMass
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Degree and absolute coefficient mass of the common monomials

A word of length n uses at most n jets from the grid. A padding letter
contributes the constant polynomial, whose mass is one.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem grid_bounds {t : ℕ} {i : Index} (hi : i ∈ grid t) :
    i.1 ≤ t ∧ i.2 ≤ t := by
  rw [grid] at hi
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hi
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hl),
    Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩

private theorem letters_bounds {t : ℕ} {e : Index →₀ ℕ} (he : e ∈ letters t) :
    e.support ⊆ grid t ∧ e.toMultiset.card ≤ 1 := by
  rw [letters] at he
  rcases Finset.mem_insert.mp he with hz | hs
  · subst e
    simp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  constructor
  · intro j hj
    have hji : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
    subst j
    exact hi
  · simp [Finsupp.toMultiset_single]

private theorem wordExps_split {t n : ℕ} {e : Index →₀ ℕ}
    (he : e ∈ wordExps t (n + 1)) :
    ∃ d ∈ wordExps t n, ∃ f ∈ letters t, d + f = e := by
  rw [wordExps] at he
  obtain ⟨⟨d, f⟩, hdf, hsum⟩ := Finset.mem_image.mp he
  obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
  exact ⟨d, hd, f, hf, hsum⟩

private theorem wordExps_bounds {t n : ℕ} {e : Index →₀ ℕ} (he : e ∈ wordExps t n) :
    e.support ⊆ grid t ∧ e.toMultiset.card ≤ n := by
  induction n generalizing e with
  | zero =>
    simp only [wordExps, Finset.mem_singleton] at he
    subst e
    simp
  | succ n ih =>
    obtain ⟨d, hd, f, hf, rfl⟩ := wordExps_split he
    obtain ⟨hgd, hdd⟩ := ih hd
    obtain ⟨hgf, hdf⟩ := letters_bounds hf
    constructor
    · exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset hgd hgf)
    · rw [Finsupp.toMultiset_add, Multiset.card_add]
      exact Nat.add_le_add hdd hdf

theorem colExps_bounds {e : Index →₀ ℕ} {t : ℕ} (he : e ∈ colExps t) :
    (∀ i ∈ e.support, i.1 ≤ t ∧ i.2 ≤ t) ∧ (e.sum fun _ n => n) ≤ t := by
  obtain ⟨hg, hd⟩ := wordExps_bounds (t := t) (n := t) he
  rw [Finsupp.card_toMultiset] at hd
  exact ⟨fun i hi => grid_bounds (hg hi), hd⟩

theorem monoExp_mem {j t : ℕ} (hj : j ∈ monoCols t) : monoExp j ∈ colExps t := by
  rw [monoCols] at hj
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
  rw [monoExp_encode]
  exact he

theorem monoExp_bounds {j t : ℕ} (hj : j ∈ monoCols t) :
    (∀ i ∈ (monoExp j).support, i.1 ≤ t ∧ i.2 ≤ t) ∧
      ((monoExp j).sum fun _ n => n) ≤ t :=
  colExps_bounds (monoExp_mem hj)

theorem jetMassRate_ge_one (t : ℕ) : 1 ≤ jetMassConstant * (Nat.factorial t : ℝ) := by
  refine one_le_mul_of_one_le_of_one_le jetMassConstant_ge_one ?_
  exact_mod_cast (show 1 ≤ Nat.factorial t from Nat.factorial_pos t)

private theorem colTest_add (e f : Index →₀ ℕ) :
    colTest (e + f) = colTest e * colTest f := by
  unfold colTest
  rw [MvPolynomial.monomial_mul, one_mul]

private theorem colTest_zero : colTest 0 = 1 := rfl

private theorem colTest_single (i : Index) :
    colTest (Finsupp.single i 1) = MvPolynomial.X i := rfl

private theorem letters_mass {t : ℕ} {e : Index →₀ ℕ} (he : e ∈ letters t) :
    (∑' l : ℕ, ‖coefficients (colTest e) (l + 1)‖) ≤
      jetMassConstant * (Nat.factorial t : ℝ) := by
  rw [letters] at he
  rcases Finset.mem_insert.mp he with hz | hs
  · subst e
    rw [colTest_zero]
    exact coefficients_one_mass.trans (jetMassRate_ge_one t)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  rw [colTest_single]
  exact (coefficients_X_mass i).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le (grid_bounds hi).2))
    (zero_le_one.trans jetMassConstant_ge_one))

private theorem wordExps_mass {t n : ℕ} {e : Index →₀ ℕ} (he : e ∈ wordExps t n) :
    (∑' l : ℕ, ‖coefficients (colTest e) (l + 1)‖) ≤
      (jetMassConstant * (Nat.factorial t : ℝ)) ^ n := by
  induction n generalizing e with
  | zero =>
    simp only [wordExps, Finset.mem_singleton] at he
    subst e
    rw [colTest_zero, pow_zero]
    exact coefficients_one_mass
  | succ n ih =>
    obtain ⟨d, hd, f, hf, rfl⟩ := wordExps_split he
    rw [colTest_add, pow_succ]
    refine (coefficients_mul_mass _ _).trans ?_
    exact mul_le_mul (ih hd) (letters_mass hf) (tsum_nonneg fun _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans (jetMassRate_ge_one t)) n)

theorem monoBasis_mass {t j : ℕ} (hj : j ∈ monoCols t) :
    (∑' l : ℕ, ‖coefficients (monoBasis j) (l + 1)‖) ≤
      (jetMassConstant * (Nat.factorial t : ℝ)) ^ t :=
  wordExps_mass (t := t) (n := t) (monoExp_mem hj)

theorem monoCols_mass (t : ℕ) :
    (∑ j ∈ monoCols t, ∑' l : ℕ, ‖coefficients (monoBasis j) (l + 1)‖) ≤
      ((((t + 1) ^ 2 + 1) ^ t : ℕ) : ℝ) * (jetMassConstant * (Nat.factorial t : ℝ)) ^ t := by
  calc
    _ ≤ ∑ _j ∈ monoCols t, (jetMassConstant * (Nat.factorial t : ℝ)) ^ t :=
      Finset.sum_le_sum fun _ hj => monoBasis_mass hj
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_monoCols t))
        (pow_nonneg (zero_le_one.trans (jetMassRate_ge_one t)) t)

end Secondgen.Admission.OZDIAsym.DensityOne

end
