import OZDI_asym.DensityOne.PartialBound
import OZDI_asym.DensityOne.MonoDegree
import OZDI_asym.DensityOne.Monomials
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover polynomial coefficients by descent on total degree

The prime derivative estimate reduces the required coefficient range from
L^(d+1) to L^d. Each nonconstant coefficient occurs in one partial derivative
with a positive integer multiplier. The coefficient at arithmetic index one
then recovers the constant term after subtracting the nonconstant terms.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open MvPolynomial

theorem support_test_subset_colExps {P : Test} {t : ℕ}
    (hvar : P.vars ⊆ grid t) (hdeg : P.totalDegree ≤ t) :
    P.support ⊆ colExps t := by
  intro e he
  apply mem_wordExps (t := t) (n := t) e
  · rw [Finsupp.card_toMultiset]
    exact (le_totalDegree he).trans hdeg
  · exact Finset.Subset.trans (support_subset_vars_of_mem_support he) hvar

private theorem partial_support {P : Test} {j : Index} {m : Index →₀ ℕ}
    (hm : m ∈ (pderiv j P).support) : m + Finsupp.single j 1 ∈ P.support := by
  by_contra hn
  have hh := mem_support_iff.mp hm
  rw [coeff_pderiv, notMem_support_iff.mp hn, zero_mul] at hh
  exact hh rfl

private theorem partial_grid {P : Test} {t : ℕ} (hvar : P.vars ⊆ grid t) (j : Index) :
    (pderiv j P).vars ⊆ grid t := by
  intro k hk
  obtain ⟨m, hm, hkm⟩ := (mem_vars_iff_mem_support k).mp hk
  refine hvar (support_subset_vars_of_mem_support (partial_support hm) ?_)
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  have hmk := Finsupp.mem_support_iff.mp hkm
  omega

private theorem partial_degree {P : Test} {d : ℕ}
    (hdeg : P.totalDegree ≤ d + 1) (j : Index) : (pderiv j P).totalDegree ≤ d := by
  rw [totalDegree_eq]
  apply Finset.sup_le
  intro m hm
  have h : (m + Finsupp.single j 1).toMultiset.card ≤ d + 1 := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree (partial_support hm)).trans hdeg
  rw [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single,
    one_smul, Multiset.card_singleton] at h
  exact Nat.le_of_succ_le_succ h

private theorem nonconstant_bound {P : Test} {t : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hvar : P.vars ⊆ grid t)
    (hp : ∀ j ∈ grid t, ∀ m, ‖(pderiv j P).coeff m‖ ≤ M) :
    ∀ e ≠ 0, ‖P.coeff e‖ ≤ M := by
  intro e he
  by_cases hs : e ∈ P.support
  · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr he
    have hle : Finsupp.single j 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    let m := e - Finsupp.single j 1
    have heq : m + Finsupp.single j 1 = e := tsub_add_cancel_of_le hle
    have h := hp j (hvar (support_subset_vars_of_mem_support hs hj)) m
    rw [coeff_pderiv, heq, norm_mul, ← Nat.cast_succ, Complex.norm_natCast] at h
    exact (le_mul_of_one_le_right (norm_nonneg _)
      (Nat.one_le_cast.mpr (Nat.succ_pos (m j)))).trans h
  · rw [notMem_support_iff.mp hs, norm_zero]
    exact hM

private theorem constant_bound {P : Test} {t : ℕ} {B δ M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hcount : ((colExps t).card : ℝ) ≤ B)
    (hm : ∀ e ∈ colExps t, ‖coefficients (colTest e) 1‖ ≤ B)
    (hs : P.support ⊆ colExps t) (hv : ‖coefficients P 1‖ ≤ δ)
    (hn : ∀ e ≠ 0, ‖P.coeff e‖ ≤ M) :
    ‖P.coeff 0‖ ≤ δ + B * (M * B) := by
  let f := fun e => P.coeff e * coefficients (colTest e) 1
  have hz : (0 : Index →₀ ℕ) ∈ colExps t :=
    mem_wordExps (t := t) (n := t) 0 (by simp) (by simp)
  have hf : f 0 = P.coeff 0 := by
    change P.coeff 0 * coefficients (1 : Test) 1 = P.coeff 0
    simp [coefficients]
  have hex : coefficients P 1 = ∑ e ∈ colExps t, f e := coefficients_colExps hs 0
  rw [← Finset.add_sum_erase _ _ hz, hf] at hex
  have heq : P.coeff 0 = coefficients P 1 - ∑ e ∈ (colExps t).erase 0, f e :=
    eq_sub_iff_add_eq.mpr hex.symm
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add hv ?_)
  calc
    _ ≤ ∑ e ∈ (colExps t).erase 0, ‖f e‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ (colExps t).erase 0, M * B := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
      unfold f
      rw [norm_mul]
      exact mul_le_mul (hn e hne) (hm e hmem) (norm_nonneg _) hM
    _ ≤ B * (M * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))).trans hcount)
        (mul_nonneg hM hB)

private theorem degree_loss {B M δ : ℝ} (hB : 2 ≤ B) (hM : 0 ≤ M) (hδ : δ ≤ M) :
    δ + B * (M * B) ≤ M * B ^ 4 := by
  have h2 : 2 ≤ B ^ 2 := by nlinarith
  have hp : 1 + B ^ 2 ≤ B ^ 4 := by
    nlinarith only [h2, mul_le_mul_of_nonneg_right h2 (sq_nonneg B)]
  calc
    _ ≤ M + B * (M * B) := add_le_add hδ le_rfl
    _ = M * (1 + B ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hM

theorem degree_bound {t L s d : ℕ} {B δ : ℝ} (hB : 2 ≤ B)
    (hg : ((grid t).card : ℝ) ≤ B) (hs : (s : ℝ) ≤ B)
    (hj : ∀ j ∈ grid t, ∀ n : ℕ, ‖jetAF j n‖ ≤ B)
    (hprime : PrimeBound t L B) (hL : 1 ≤ L) (hsize : L ^ d ≤ s)
    (hcount : ((colExps t).card : ℝ) ≤ B)
    (hm : ∀ e ∈ colExps t, ‖coefficients (colTest e) 1‖ ≤ B)
    (hd : 0 ≤ δ) (P : Test) (hvar : P.vars ⊆ grid t) (hdeg : P.totalDegree ≤ d)
    (hdt : d ≤ t) (hv : ∀ n ≤ L ^ d, ‖coefficients P n‖ ≤ δ) :
    ∀ e, ‖P.coeff e‖ ≤ δ * B ^ ((8 * s + 4) * d) := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  suffices hh : ∀ (q : ℕ) (D : ℝ) (Q : Test), L ^ q ≤ s → 0 ≤ D →
      Q.vars ⊆ grid t → Q.totalDegree ≤ q → q ≤ t →
      (∀ n ≤ L ^ q, ‖coefficients Q n‖ ≤ D) →
      ∀ e, ‖Q.coeff e‖ ≤ D * B ^ ((8 * s + 4) * q) from
    hh d δ P hsize hd hvar hdeg hdt hv
  intro q
  induction q with
  | zero =>
    intro D Q _ hD hvars hdegree hqt hval e
    rw [Nat.mul_zero, pow_zero, mul_one]
    have hn : ∀ a ≠ 0, ‖Q.coeff a‖ ≤ 0 := by
      intro a ha
      have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdegree)
      rw [heq, coeff_C_of_ne_zero ha]
      simp
    by_cases he : e = 0
    · subst e
      have h := constant_bound h0 le_rfl hcount hm
        (support_test_subset_colExps hvars (hdegree.trans hqt))
        (hval 1 (one_le_pow₀ hL)) hn
      simpa only [zero_mul, mul_zero, add_zero] using h
    · exact (hn e he).trans hD
  | succ q ih =>
    intro D Q hlen hD hvars hdegree hqt hval e
    let M := D * B ^ (8 * s) * B ^ ((8 * s + 4) * q)
    have hDM : D ≤ M :=
      (le_mul_of_one_le_right hD (show 1 ≤ B ^ (8 * s) from one_le_pow₀ h1)).trans
        (le_mul_of_one_le_right (mul_nonneg hD (pow_nonneg h0 _)) (one_le_pow₀ h1))
    have hM : 0 ≤ M := hD.trans hDM
    have hsmall : L ^ q ≤ s := (pow_le_pow_right₀ hL (Nat.le_succ q)).trans hlen
    have hpartial : ∀ j ∈ grid t, ∀ m, ‖(pderiv j Q).coeff m‖ ≤ M := by
      intro j hjg
      refine ih (D * B ^ (8 * s)) (pderiv j Q) hsmall
        (mul_nonneg hD (pow_nonneg h0 _)) (partial_grid hvars j)
        (partial_degree hdegree j) ((Nat.le_succ q).trans hqt) ?_
      intro n hn
      rw [pow_succ'] at hlen hval
      exact (partial_bound Q hvars hB hg hs hj hprime D hD (L ^ q) hlen hval j hjg n hn).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 8 hsmall)) hD)
    have hn := nonconstant_bound hM hvars hpartial
    have hfinish : M * B ^ 4 = D * B ^ ((8 * s + 4) * (q + 1)) := by
      unfold M
      rw [mul_assoc D, mul_assoc D, ← pow_add, ← pow_add,
        show 8 * s + (8 * s + 4) * q + 4 = (8 * s + 4) * (q + 1) by ring]
    rw [← hfinish]
    by_cases he : e = 0
    · subst e
      exact (constant_bound h0 hM hcount hm
        (support_test_subset_colExps hvars (hdegree.trans hqt))
        (hval 1 (one_le_pow₀ hL)) hn).trans (degree_loss hB hM hDM)
    · exact (hn e he).trans (le_mul_of_one_le_right hM (one_le_pow₀ h1))

end Secondgen.Admission.OZDIAsym.DensityOne

end
