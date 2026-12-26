import TheEndOfRH.GL2LitSymAnchor.Spine.Factor
import TheEndOfRH.GL2LitSymAnchor.Spine.IdealCount
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Give each ideal its own exponent vector. Equal integer norms do not
identify distinct ideals. The count of divisors uses a finite order interval. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym.IdealCount

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid
open scoped NumberField Classical BigOperators nonZeroDivisors

universe u
variable {K : Type u} [Field K] [NumberField K]

private theorem integral_ne (I : Integral K) : I.val ≠ 0 :=
  nonZeroDivisors.ne_zero I.property

def powers (I : Integral K) : PrimePlace K →₀ ℕ where
  support := (Ideal.finite_factors (integral_ne I)).toFinset
  toFun := fun v => multiplicity v.asIdeal I.val
  mem_support_toFun := by
    intro v
    rw [Set.Finite.mem_toFinset]
    exact multiplicity_ne_zero.symm

theorem mem_powers (I : Integral K) (v : PrimePlace K) :
    v ∈ (powers I).support ↔ v.asIdeal ∣ I.val :=
  (Ideal.finite_factors (integral_ne I)).mem_toFinset

theorem reconstruct (I : Integral K) :
    (∏ v ∈ (powers I).support, v.asIdeal ^ powers I v) = I.val := by
  have he := Ideal.finprod_heightOneSpectrum_pow_multiplicity (integral_ne I)
  rw [finprod_eq_finsetProd_of_mulSupport_subset (s := (powers I).support)] at he
  · exact he
  · intro v hv
    by_contra hn
    have hz : multiplicity v.asIdeal I.val = 0 :=
      Finsupp.notMem_support_iff.mp hn
    apply hv
    exact (congrArg (fun k : ℕ => v.asIdeal ^ k) hz).trans (pow_zero _)

theorem powers_injective : Function.Injective (powers (K := K)) := by
  intro I J h
  apply Subtype.ext
  exact (reconstruct I).symm.trans (by rw [h]; exact reconstruct J)

theorem norm_powers (I : Integral K) : eulerNorm (powers I) = Ideal.absNorm I.val := by
  have he := congrArg (fun J : Ideal (𝓞 K) => Ideal.absNorm J) (reconstruct I)
  simp only [map_prod, map_pow] at he
  exact he

theorem le_powers {I J : Integral K} (h : J.val ∣ I.val) :
    powers J ≤ powers I := by
  intro v
  exact v.multiplicity_le_of_ideal_ge (Ideal.dvd_iff_le.mp h) (integral_ne I)

/-- Count only divisors in a prescribed finite set. -/
theorem divisor_weight (F : CuspEigen K) (S : Finset (PrimePlace K))
    (hlarge : ∀ v, v ∉ S → 2 ≤ ‖eigenvalue F v‖)
    (I : Integral K) (hi : ∀ v ∈ S, ¬ v.asIdeal ∣ I.val)
    (B : Finset (Integral K)) :
    ((B.filter fun J => J.val ∣ I.val).card : ℝ) ≤ eulerWeight F (powers I) := by
  have hcard : (B.filter fun J => J.val ∣ I.val).card ≤
      (Finset.Iic (powers I)).card := by
    refine Finset.card_le_card_of_injOn powers ?_ powers_injective.injOn
    intro J hJ
    exact Finset.mem_Iic.mpr (le_powers (Finset.mem_filter.mp hJ).2)
  refine (Nat.cast_le.mpr hcard : ((B.filter fun J => J.val ∣ I.val).card : ℝ) ≤
    ((Finset.Iic (powers I)).card : ℝ)).trans ?_
  rw [Finsupp.card_Iic]
  simp only [Nat.card_Iic, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  unfold eulerWeight
  refine Finset.prod_le_prod (fun v _ => by positivity) ?_
  intro v hv
  have hgood : v ∉ S := fun h => hi v h ((mem_powers I v).mp hv)
  have htrace : 4 ≤ ‖eigenvalue F v‖ ^ 2 := by
    nlinarith only [hlarge v hgood, sq_nonneg (‖eigenvalue F v‖ - 2)]
  exact factor_linear htrace _

/-- The extra finite box covers the support of the infinite sum at j. -/
theorem subsum (F : CuspEigen K) {j : ℕ} (hj : 1 ≤ j)
    (T : Finset (Integral K)) :
    (∑ I ∈ T, eulerTerm F j (powers I)) ≤ eulerSeries F j := by
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).eventually
    (Filter.eventually_ge_atTop j)).exists
  have hcut : j ≤ cutoff n :=
    hn.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_succ n))
  let ι : Assignment F n → PrimePlace K →₀ ℕ := EulerBox.extend
  let U := T.image powers ∪ Finset.univ.image ι
  have he : eulerSeries F j = ∑ z ∈ U, eulerTerm F j z := by
    unfold eulerSeries
    apply tsum_eq_sum
    intro z hz
    unfold eulerTerm
    refine if_neg ?_
    rintro ⟨hnorm, hg⟩
    obtain ⟨e, he⟩ := EulerBox.recover hj hcut z hnorm hg
    exact hz (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)))
  rw [he]
  have hsub : T.image powers ⊆ U := Finset.subset_union_left
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := eulerTerm F j) hsub
    (fun z _ _ => eulerTerm_nonneg F j z)
  rw [Finset.sum_image powers_injective.injOn] at hle
  exact hle

theorem sum_weight_le (F : CuspEigen K) (S : Finset (PrimePlace K))
    (hS : F.bad ⊆ S) (X : ℕ) :
    (∑ I ∈ bag S (X : ℝ), eulerWeight F (powers I)) ≤
      ∑ j ∈ Finset.Icc 1 X, eulerSeries F j := by
  let T := bag S (X : ℝ)
  have hone (I : Integral K) (hI : I ∈ T) :
      eulerWeight F (powers I) = ∑ j ∈ Finset.Icc 1 X, eulerTerm F j (powers I) := by
    obtain ⟨hb, hg⟩ := (mem_bag S (X : ℝ) I).mp hI
    have hi : eulerNorm (powers I) ∈ Finset.Icc 1 X := by
      rw [norm_powers, Finset.mem_Icc]
      exact ⟨Ideal.absNorm_pos_of_nonZeroDivisors I, by exact_mod_cast hb⟩
    rw [Finset.sum_eq_single_of_mem (eulerNorm (powers I)) hi]
    · have hgood : ∀ v ∈ (powers I).support, v ∉ F.bad :=
        fun v hv h => hg v (hS h) ((mem_powers I v).mp hv)
      unfold eulerTerm
      rw [if_pos ⟨rfl, hgood⟩]
    · intro j _ hj
      unfold eulerTerm
      exact if_neg (fun h => hj h.1.symm)
  calc
    _ = ∑ I ∈ T, ∑ j ∈ Finset.Icc 1 X, eulerTerm F j (powers I) :=
      Finset.sum_congr rfl hone
    _ = ∑ j ∈ Finset.Icc 1 X, ∑ I ∈ T, eulerTerm F j (powers I) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun _ hj => subsum F (Finset.mem_Icc.mp hj).1 T

end R07GL2.LitSym.IdealCount
end
