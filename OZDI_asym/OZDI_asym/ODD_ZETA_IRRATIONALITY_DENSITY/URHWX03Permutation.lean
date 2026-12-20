import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Labels
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# WX-03. Recovering a finite Dirichlet list

Equality on the strip gives equality of the prime logarithmic coefficients.
Primes in progressions recover the two character sums on a common unit
group. If the second list has distinct primitive characters, orthogonality
gives a bijection of the slots. Comparison of primitive parts then rules
out every genuine deletion on the first side.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH Filter Set
open scoped Classical Topology

namespace Lists

variable {k l : ℕ} (A : Fin k → Label) (B : Fin l → Label)

def Same : Prop :=
  ∀ s, InCriticalStrip s → (∏ i, (A i).value s) = ∏ j, (B j).value s

private theorem regular :
    DifferentiableOn ℂ (fun s => ∏ i, (A i).value s) ({1}ᶜ : Set ℂ) :=
  DifferentiableOn.fun_finsetProd fun i _ => (A i).regular

theorem off_pole (h : Same A B) {s : ℂ} (hs : s ≠ 1) :
    (∏ i, (A i).value s) = ∏ j, (B j).value s := by
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  obtain ⟨z, hz, he⟩ := match_of_strip (a := fun w => ∏ i, (A i).value w)
    (b := fun w => ∏ j, (B j).value w) h
  exact ((regular A).analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_frequently_eq
    ((regular B).analyticOnNhd isOpen_compl_singleton) hc
    (show z ∈ ({1}ᶜ : Set ℂ) from strip_avoids_pole hz) he hs

theorem log_product :
    EulerLog (∑ i, (A i).coeff) (fun s => ∏ i, (A i).value s) :=
  EulerLog.prod (u := fun i => (A i).coeff) (v := fun i => (A i).value)
    (fun i => (A i).eulerLog)

theorem prime_sum (h : Same A B) {p : ℕ} (hp : p.Prime) :
    (∑ i, (A i).χ p) = ∑ j, (B j).χ p := by
  have he := (log_product A).coeff_eq (log_product B) (fun s hs =>
    off_pole A B h (by intro h1; rw [h1, Complex.one_re] at hs; exact lt_irrefl _ hs)) hp.ne_zero
  rw [Finset.sum_apply, Finset.sum_apply] at he
  exact (Finset.sum_congr rfl fun i _ => ((A i).coeff_prime hp).symm).trans
    (he.trans (Finset.sum_congr rfl fun j _ => (B j).coeff_prime hp))

private theorem common :
    ∃ M : ℕ, NeZero M ∧ (∀ i, (A i).q ∣ M) ∧ (∀ j, (B j).q ∣ M) := by
  let a := ∏ i, (A i).q
  let b := ∏ j, (B j).q
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (A i).nz.out
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (B j).nz.out
  refine ⟨a * b, ⟨mul_ne_zero ha hb⟩, fun i => ?_, fun j => ?_⟩
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (A i).q) (Finset.mem_univ i)) b
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (B j).q) (Finset.mem_univ j)) a

theorem raised_sum (h : Same A B) {M : ℕ} [NeZero M]
    (ha : ∀ i, (A i).q ∣ M) (hb : ∀ j, (B j).q ∣ M) (x : ZMod M) :
    (∑ i, (A i).raise (ha i) x) = ∑ j, (B j).raise (hb j) x := by
  by_cases hu : IsUnit x
  · obtain ⟨p, _, hp, hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu 0
    rw [← hpx] at hu ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => (A i).raise_apply (ha i) hu) ?_
    exact (prime_sum A B h hp).trans
      (Finset.sum_congr rfl fun j _ => ((B j).raise_apply (hb j) hu).symm)
  · simp only [MulChar.map_nonunit _ hu, Finset.sum_const_zero]

private theorem size {M : ℕ} [NeZero M]
    {a : Fin k → DirichletCharacter ℂ M} {b : Fin l → DirichletCharacter ℂ M}
    (h : ∀ x, (∑ i, a i x) = ∑ j, b j x) : k = l := by
  have hc : (k : ℂ) = (l : ℂ) := by simpa using h 1
  exact_mod_cast hc

theorem length_eq (h : Same A B) : k = l := by
  obtain ⟨M, hM, ha, hb⟩ := common A B
  exact size (a := fun i => (A i).raise (ha i)) (b := fun j => (B j).raise (hb j))
    (raised_sum A B h ha hb)

private theorem extract {M : ℕ} [NeZero M]
    (a : Fin k → DirichletCharacter ℂ M) (b : Fin l → DirichletCharacter ℂ M)
    (hb : Function.Injective b) (h : ∀ x, (∑ i, a i x) = ∑ j, b j x) (t : Fin l) :
    ∃ i, a i = b t := by
  by_contra! hmiss
  let c := (b t)⁻¹
  have he : (∑ i, ∑ x, (a i * c) x) = ∑ j, ∑ x, (b j * c) x := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [MulChar.mul_apply, ← Finset.sum_mul, h]
  have hz : (∑ i, ∑ x, (a i * c) x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => MulChar.sum_eq_zero_of_ne_one ?_
    exact fun hh => hmiss i (mul_inv_eq_one.mp hh)
  have ht : (∑ j, ∑ x, (b j * c) x) = (Fintype.card (ZMod M)ˣ : ℂ) := by
    rw [Finset.sum_eq_single t]
    · have htc : b t * c = 1 := mul_inv_cancel (b t)
      rw [htc, MulChar.sum_one_eq_card_units]
    · intro j _ hj
      exact MulChar.sum_eq_zero_of_ne_one fun hh => hj (hb (mul_inv_eq_one.mp hh))
    · simp
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card (ZMod M)ˣ : ℂ) ≠ 0)
    (ht.symm.trans (he.symm.trans hz))

/-- This reconstructs the specified primitive factors, with multiplicity.
No distinctness assumption on the proposed list A is necessary. -/
theorem permutation (h : Same A B) (hb : Function.Injective (fun j => (B j).core)) :
    ∃ e : Fin l ≃ Fin k, ∀ j, (A (e j)).core = (B j).core := by
  obtain ⟨M, hM, da, db⟩ := common A B
  let a := fun i => (A i).raise (da i)
  let b := fun j => (B j).raise (db j)
  have hi : Function.Injective b := fun i j he =>
    hb ((B i).core_eq (b := B j) (db i) (db j) he)
  choose f hf using extract a b hi (raised_sum A B h da db)
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun i j he => hi ((hf i).symm.trans ((congrArg a he).trans (hf j))), ?_⟩
    simpa only [Fintype.card_fin] using (length_eq A B h).symm
  exact ⟨Equiv.ofBijective f hbij, fun j =>
    (A (f j)).core_eq (b := B j) (da (f j)) (db j) (hf j)⟩

end Lists

end Secondgen.Admission.OddURH.WX03

end
