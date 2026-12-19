import OZDI_asym.DensityOne.Tests
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Order

/-!
# A common monomial family for all integer rows in a square

Each letter contributes zero or one coordinate. Words of length t therefore
cover every exponent of degree at most t, including the constant exponent.
The numerical column labels below are independent of the test polynomial.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def grid (t : ℕ) : Finset Index :=
  (Finset.range (t + 1)).product (Finset.range (t + 1))

def letters (t : ℕ) : Finset (Index →₀ ℕ) :=
  insert 0 ((grid t).image fun i => Finsupp.single i 1)

def wordExps (t : ℕ) : ℕ → Finset (Index →₀ ℕ)
  | 0 => {0}
  | n + 1 => ((wordExps t n).product (letters t)).image fun p => p.1 + p.2

def colExps (t : ℕ) : Finset (Index →₀ ℕ) := wordExps t t

private theorem card_letters (t : ℕ) : (letters t).card ≤ (t + 1) ^ 2 + 1 := by
  have hg : (grid t).card = (t + 1) ^ 2 := by
    rw [grid, Finset.card_product, Finset.card_range, pow_two]
  unfold letters
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact Finset.card_image_le.trans hg.le

private theorem card_wordExps (t n : ℕ) :
    (wordExps t n).card ≤ ((t + 1) ^ 2 + 1) ^ n := by
  induction n with
  | zero => simp [wordExps]
  | succ n ih =>
    rw [wordExps, pow_succ]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul ih (card_letters t)

theorem card_colExps (t : ℕ) :
    (colExps t).card ≤ ((t + 1) ^ 2 + 1) ^ t := card_wordExps t t

private theorem mem_wordExps {t n : ℕ} (e : Index →₀ ℕ)
    (hd : e.toMultiset.card ≤ n) (hg : e.support ⊆ grid t) :
    e ∈ wordExps t n := by
  induction n generalizing e with
  | zero =>
    have hz : e.toMultiset = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have he : e = 0 := by
      rw [← Finsupp.toMultiset_toFinsupp e, hz, Multiset.toFinsupp_zero]
    simp [wordExps, he]
  | succ n ih =>
    rw [wordExps]
    by_cases hz : e = 0
    · subst e
      have hzero : (0 : Index →₀ ℕ) ∈ wordExps t n := ih 0 (by simp) (by simp)
      exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr
        ⟨hzero, Finset.mem_insert_self _ _⟩, zero_add _⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hle : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    let d := e - Finsupp.single i 1
    have he : d + Finsupp.single i 1 = e := tsub_add_cancel_of_le hle
    have hd' : d.toMultiset.card ≤ n := by
      rw [← he, Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single,
        one_smul, Multiset.card_singleton] at hd
      exact Nat.le_of_succ_le_succ hd
    have hm : d ∈ wordExps t n := ih d hd' (Finset.Subset.trans Finsupp.support_tsub hg)
    have hl : Finsupp.single i 1 ∈ letters t :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hg hi, rfl⟩)
    exact Finset.mem_image.mpr ⟨(d, Finsupp.single i 1), Finset.mem_product.mpr ⟨hm, hl⟩, he⟩

theorem support_liftTest_subset_colExps {P : IntTest} {t : ℕ}
    (hdeg : P.totalDegree ≤ t) (hvars : ∀ i ∈ P.vars, i.1 ≤ t ∧ i.2 ≤ t) :
    (liftTest P).support ⊆ colExps t := by
  intro e he
  have hs : e ∈ P.support := MvPolynomial.support_map_subset (Int.castRingHom ℂ) P he
  change e ∈ wordExps t t
  apply mem_wordExps
  · rw [Finsupp.card_toMultiset]
    exact (MvPolynomial.le_totalDegree hs).trans hdeg
  · intro i hi
    obtain ⟨h₁, h₂⟩ := hvars i (MvPolynomial.support_subset_vars_of_mem_support hs hi)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),
      Finset.mem_range.mpr (Nat.lt_succ_of_le h₂)⟩

def colTest (e : Index →₀ ℕ) : Test := MvPolynomial.monomial e 1

theorem coefficients_colExps {P : Test} {t : ℕ}
    (hs : P.support ⊆ colExps t) (l : ℕ) :
    coefficients P (l + 1) =
      ∑ e ∈ colExps t, P.coeff e * coefficients (colTest e) (l + 1) := by
  have heq : P = ∑ e ∈ colExps t, P.coeff e • colTest e := by
    calc
      P = ∑ e ∈ P.support, P.coeff e • colTest e := by
        simp only [colTest, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
          MvPolynomial.support_sum_monomial_coeff]
      _ = _ := Finset.sum_subset hs (fun e _ h => by
        rw [MvPolynomial.notMem_support_iff.mp h, zero_smul])
  let ev : ArithmeticFunction ℂ →+ ℂ :=
    { toFun := fun f => f (l + 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  calc
    coefficients P (l + 1) =
        ev (MvPolynomial.aeval jetAF (∑ e ∈ colExps t, P.coeff e • colTest e)) :=
      congrArg (fun Q : Test => ev (MvPolynomial.aeval jetAF Q)) heq
    _ = _ := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul] <;> rfl

/-- Numerical labels match the interface used by the coefficient frames. -/
def monoCols (t : ℕ) : Finset ℕ := (colExps t).image Encodable.encode

def monoExp (j : ℕ) : Index →₀ ℕ :=
  Function.invFun (Encodable.encode : (Index →₀ ℕ) → ℕ) j

theorem monoExp_encode (e : Index →₀ ℕ) : monoExp (Encodable.encode e) = e :=
  Function.leftInverse_invFun Encodable.encode_injective e

def monoBasis (j : ℕ) : Test := colTest (monoExp j)

def monoRow (P : IntTest) (j : ℕ) : ℂ := (liftTest P).coeff (monoExp j)

theorem card_monoCols (t : ℕ) :
    (monoCols t).card ≤ ((t + 1) ^ 2 + 1) ^ t :=
  Finset.card_image_le.trans (card_colExps t)

theorem monoRow_repr {P : IntTest} {t : ℕ}
    (hdeg : P.totalDegree ≤ t) (hvars : ∀ i ∈ P.vars, i.1 ≤ t ∧ i.2 ≤ t) (l : ℕ) :
    coefficients (liftTest P) (l + 1) =
      ∑ j ∈ monoCols t, monoRow P j * coefficients (monoBasis j) (l + 1) := by
  have hinj : Function.Injective (Encodable.encode : (Index →₀ ℕ) → ℕ) :=
    Encodable.encode_injective
  rw [coefficients_colExps (support_liftTest_subset_colExps hdeg hvars) l,
    monoCols, Finset.sum_image hinj.injOn]
  simp only [monoRow, monoBasis, monoExp_encode]

theorem monoRow_int (P : IntTest) (j : ℕ) : ∃ z : ℤ, monoRow P j = (z : ℂ) := by
  refine ⟨P.coeff (monoExp j), ?_⟩
  rw [monoRow, liftTest, MvPolynomial.coeff_map] <;> rfl

theorem monoRow_nonzero {P : IntTest} {t : ℕ} (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ t) (hvars : ∀ i ∈ P.vars, i.1 ≤ t ∧ i.2 ≤ t) :
    ∃ j ∈ monoCols t, monoRow P j ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr (liftTest_ne_zero hP)
  have hm := support_liftTest_subset_colExps hdeg hvars he
  refine ⟨Encodable.encode e, Finset.mem_image.mpr ⟨e, hm, rfl⟩, ?_⟩
  rw [monoRow, monoExp_encode]
  exact MvPolynomial.mem_support_iff.mp he

theorem monoRow_bound (P : IntTest) (j : ℕ) : ‖monoRow P j‖ ≤ complexHeight (liftTest P) := by
  classical
  unfold monoRow complexHeight
  by_cases hs : (liftTest P).support.Nonempty
  · rw [dif_pos hs]
    by_cases hm : monoExp j ∈ (liftTest P).support
    · exact Finset.le_sup' (fun e => ‖(liftTest P).coeff e‖) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      obtain ⟨e, he⟩ := hs
      exact (norm_nonneg _).trans (Finset.le_sup' (fun d => ‖(liftTest P).coeff d‖) he)
  · rw [dif_neg hs]
    have hm : monoExp j ∉ (liftTest P).support := fun h => hs ⟨_, h⟩
    rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]

end Secondgen.Admission.OZDIAsym.DensityOne

end
