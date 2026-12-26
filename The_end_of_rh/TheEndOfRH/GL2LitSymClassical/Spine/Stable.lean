import TheEndOfRH.GL2LitSym.main

/-!
One stage-independent arithmetic sequence for the incomplete self-pair.

A multi-index is any finitely supported function on prime ideals. The
condition on the product norm forces each contributing multi-index into
the finite box already used in GoodEuler. This reindexing does not use
the analytic continuation of an L-function or the symmetric-power CX.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]

def eulerNorm (z : PrimePlace K →₀ ℕ) : ℕ :=
  ∏ v ∈ z.support, q v ^ z v

def eulerWeight (F : CuspEigen K) (z : PrimePlace K →₀ ℕ) : ℝ :=
  ∏ v ∈ z.support, factor (‖eigenvalue F v‖^2) (z v)

def eulerTerm (F : CuspEigen K) (j : ℕ) (z : PrimePlace K →₀ ℕ) : ℝ :=
  if eulerNorm z = j ∧ (∀ v ∈ z.support, v ∉ F.bad) then eulerWeight F z else 0

/-- The good prime-power convolution grouped by integer norm. For every
positive j the sum is supported on a finite set, as shown below. -/
def eulerSeries (F : CuspEigen K) (j : ℕ) : ℝ :=
  ∑' z : PrimePlace K →₀ ℕ, eulerTerm F j z

namespace EulerBox

variable {F : CuspEigen K} {n : ℕ}

def extend (e : Assignment F n) : PrimePlace K →₀ ℕ :=
  Finsupp.onFinset (places F n)
    (fun v => if h : v ∈ places F n then (e ⟨v, h⟩).val else 0)
    (by
      intro v hv
      by_contra h
      exact hv (dif_neg h))

theorem inside (e : Assignment F n) (v : ↥(places F n)) :
    extend e v.val = (e v).val := by
  unfold extend
  rw [Finsupp.onFinset_apply, dif_pos v.property]

theorem supported (e : Assignment F n) : (extend e).support ⊆ places F n := by
  unfold extend
  exact Finsupp.support_onFinset_subset

theorem good (e : Assignment F n) : ∀ v ∈ (extend e).support, v ∉ F.bad := by
  intro v hv
  exact ((mem_places F n v).mp (supported e hv)).1

theorem injective : Function.Injective (extend : Assignment F n → PrimePlace K →₀ ℕ) := by
  intro x y he
  funext v
  apply Fin.ext
  rw [← inside x v, ← inside y v, he]

/-- Coordinates added outside the actual support contribute the identity. -/
theorem product {M : Type*} [CommMonoid M] (e : Assignment F n)
    (g : PrimePlace K → ℕ → M) (hzero : ∀ v, g v 0 = 1) :
    (∏ v ∈ (extend e).support, g v (extend e v)) =
      ∏ v : ↥(places F n), g v.val (e v).val := by
  calc
    _ = ∏ v ∈ places F n, g v (extend e v) := by
      refine Finset.prod_subset (supported e) ?_
      intro v _ hv
      rw [Finsupp.notMem_support_iff.mp hv, hzero]
    _ = ∏ v : ↥(places F n), g v.val (extend e v.val) :=
      (Finset.prod_coe_sort (places F n) (fun v => g v (extend e v))).symm
    _ = _ := by
      refine Finset.prod_congr rfl ?_
      intro v _
      rw [inside e v]

theorem norm_extend (e : Assignment F n) : eulerNorm (extend e) = normIndex F n e :=
  product e (fun v k => q v ^ k) (fun _ => pow_zero _)

theorem weight_extend (e : Assignment F n) :
    eulerWeight F (extend e) = contribution F n e :=
  product e (fun v k => factor (‖eigenvalue F v‖^2) k) (by intro v; simp [factor])

theorem term_extend (j : ℕ) (e : Assignment F n) :
    eulerTerm F j (extend e) =
      if normIndex F n e = j then contribution F n e else 0 := by
  unfold eulerTerm
  by_cases h : normIndex F n e = j
  · have hh : eulerNorm (extend e) = j ∧ (∀ v ∈ (extend e).support, v ∉ F.bad) :=
      ⟨(norm_extend e).trans h, good e⟩
    rw [if_pos hh, if_pos h, weight_extend]
  · have hh : ¬ (eulerNorm (extend e) = j ∧ (∀ v ∈ (extend e).support, v ∉ F.bad)) :=
      fun h' => h ((norm_extend e).symm.trans h'.1)
    rw [if_neg hh, if_neg h]

theorem two_le_norm (v : PrimePlace K) : 2 ≤ q v := by
  obtain ⟨_, p, f, _, hp, hf, hq, _⟩ := GL2Mismatch.place_data K
  rw [hq v]
  refine (hp v).two_le.trans ?_
  simpa only [pow_one] using Nat.pow_le_pow_right (hp v).pos (show 1 ≤ f v from hf v)

/-- The norm bound simultaneously forces membership of the prime ideal
in the finite list and the exponent bound needed for Fin (n+2). -/
theorem recover {j : ℕ} (hj : 1 ≤ j) (hcut : j ≤ cutoff n)
    (z : PrimePlace K →₀ ℕ) (hz : eulerNorm z = j)
    (hgood : ∀ v ∈ z.support, v ∉ F.bad) :
    ∃ e : Assignment F n, extend e = z := by
  have hbox : ∀ v ∈ z.support, v ∈ places F n ∧ z v < n + 2 := by
    intro v hv
    have hdiv : q v ^ z v ∣ j := by
      rw [← hz]
      exact Finset.dvd_prod_of_mem (fun w => q w ^ z w) hv
    have hpow : q v ^ z v ≤ cutoff n := (Nat.le_of_dvd hj hdiv).trans hcut
    have hq := two_le_norm v
    have hvpos : 1 ≤ z v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hsmall : q v ≤ q v ^ z v := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q v) hvpos
    refine ⟨(mem_places F n v).mpr ⟨hgood v hv, hsmall.trans hpow⟩, ?_⟩
    by_contra! hbig
    have hh : (2 : ℕ)^(n+2) ≤ 2^(n+1) :=
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hbig).trans
        (Nat.pow_le_pow_left hq (z v))).trans hpow
    rw [pow_succ (2 : ℕ) (n+1)] at hh
    have hp : 0 < (2 : ℕ)^(n+1) := by positivity
    omega
  have hbound (v : PrimePlace K) : z v < n+2 := by
    by_cases hv : v ∈ z.support
    · exact (hbox v hv).2
    · rw [Finsupp.notMem_support_iff.mp hv]
      omega
  let e : Assignment F n := fun v => ⟨z v.val, hbound v.val⟩
  refine ⟨e, ?_⟩
  apply Finsupp.ext
  intro v
  by_cases hv : v ∈ places F n
  · exact inside e ⟨v, hv⟩
  · have h₁ : v ∉ (extend e).support := fun h => hv (supported e h)
    have h₂ : v ∉ z.support := fun h => hv (hbox v h).1
    rw [Finsupp.notMem_support_iff.mp h₁, Finsupp.notMem_support_iff.mp h₂]

end EulerBox

/-- Exact cutoff agreement for every positive coefficient, at every
permitted cutoff. No stabilization limit or summability premise. -/
theorem coeff_eq_eulerSeries (F : CuspEigen K) (n j : ℕ)
    (hj : 1 ≤ j) (hcut : j ≤ cutoff n) : coeff F n j = eulerSeries F j := by
  let ι : Assignment F n → PrimePlace K →₀ ℕ := EulerBox.extend
  have hinj : Function.Injective ι := EulerBox.injective
  have hsum : eulerSeries F j = ∑ z ∈ Finset.univ.image ι, eulerTerm F j z := by
    unfold eulerSeries
    apply tsum_eq_sum
    intro z hz
    unfold eulerTerm
    refine if_neg ?_
    rintro ⟨hnorm, hgood⟩
    obtain ⟨e, he⟩ := EulerBox.recover hj hcut z hnorm hgood
    exact hz (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩)
  rw [hsum, Finset.sum_image hinj.injOn]
  unfold coeff
  refine Finset.sum_congr rfl ?_
  intro e _
  exact (EulerBox.term_extend j e).symm

theorem coeff_stable (F : CuspEigen K) (m n j : ℕ) (hj : 1 ≤ j)
    (hm : j ≤ cutoff m) (hn : j ≤ cutoff n) : coeff F m j = coeff F n j :=
  (coeff_eq_eulerSeries F m j hj hm).trans (coeff_eq_eulerSeries F n j hj hn).symm

end R07GL2.LitSym
end
