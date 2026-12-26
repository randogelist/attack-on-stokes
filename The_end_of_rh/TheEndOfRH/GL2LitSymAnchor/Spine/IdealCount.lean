import TheEndOfRH.GL2LitSymClassical.Spine.Stable
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
Positive density of nonzero integral ideals after arbitrary finite omissions.

Deleting a single new prime v subtracts the old count at x / q v.
The limit at the empty set is Mathlib's integral ideal counting theorem.
No Euler product, zero-free region or prime ideal theorem enters this estimate.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym.IdealCount

open GrandRHGL12.Arithmetic Filter
open scoped NumberField Classical Topology nonZeroDivisors

universe u
variable {K : Type u} [Field K] [NumberField K]

abbrev Integral (K : Type u) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

def bounded (S : Finset (PrimePlace K)) (x : ℝ) : Set (Integral K) :=
  {I | (Ideal.absNorm I.val : ℝ) ≤ x ∧ ∀ v ∈ S, ¬ v.asIdeal ∣ I.val}

theorem finite_bounded (S : Finset (PrimePlace K)) (x : ℝ) :
    (bounded S x).Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊x⌋₊).subset ?_
  intro I hI
  exact Nat.le_floor hI.1

def bag (S : Finset (PrimePlace K)) (x : ℝ) : Finset (Integral K) :=
  (finite_bounded S x).toFinset

@[simp] theorem mem_bag (S : Finset (PrimePlace K)) (x : ℝ) (I : Integral K) :
    I ∈ bag S x ↔ (Ideal.absNorm I.val : ℝ) ≤ x ∧ ∀ v ∈ S, ¬ v.asIdeal ∣ I.val :=
  (finite_bounded S x).mem_toFinset

theorem norm_positive (I : Integral K) : 0 < (Ideal.absNorm I.val : ℝ) :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)

theorem mul_mem {S : Finset (PrimePlace K)} {x y : ℝ} {I J : Integral K}
    (hi : I ∈ bag S x) (hj : J ∈ bag S y) : I * J ∈ bag S (x * y) := by
  rw [mem_bag] at hi hj ⊢
  constructor
  · change (Ideal.absNorm (I.val * J.val) : ℝ) ≤ x * y
    rw [map_mul, Nat.cast_mul]
    exact mul_le_mul hi.1 hj.1 (norm_positive J).le ((norm_positive I).le.trans hi.1)
  · intro w hw hd
    change w.asIdeal ∣ I.val * J.val at hd
    exact (w.prime.dvd_or_dvd hd).elim (hi.2 w hw) (hj.2 w hw)

private theorem empty_count (x : ℝ) :
    (bag (∅ : Finset (PrimePlace K)) x).card =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm I.val : ℝ) ≤ x} := by
  have he : bounded (∅ : Finset (PrimePlace K)) x =
      {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm I.val : ℝ) ≤ x} := by
    ext I
    simp [bounded]
  exact (Set.ncard_eq_toFinset_card _ (finite_bounded (∅ : Finset (PrimePlace K)) x)).symm.trans
    ((congrArg Set.ncard he).trans (Nat.card_coe_set_eq _).symm)

private theorem distinct_not_dvd {v w : PrimePlace K} (h : v ≠ w) :
    ¬ w.asIdeal ∣ v.asIdeal := by
  intro hd
  apply h
  exact IsDedekindDomain.HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hd))

theorem card_insert (S : Finset (PrimePlace K)) (v : PrimePlace K) (hv : v ∉ S)
    (x : ℝ) :
    (bag S (x / (q v : ℝ))).card + (bag (insert v S) x).card = (bag S x).card := by
  have hq : 0 < q v := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (EulerBox.two_le_norm v)
  have hQ : 0 < (q v : ℝ) := Nat.cast_pos.mpr hq
  let P : Integral K := ⟨v.asIdeal, Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp hq⟩
  let A (I : Integral K) := v.asIdeal ∣ I.val
  have hmul (J : Integral K) :
      P * J ∈ bag S x ↔ J ∈ bag S (x / (q v : ℝ)) := by
    rw [mem_bag, mem_bag, le_div_iff₀ hQ]
    change (Ideal.absNorm (v.asIdeal * J.val) : ℝ) ≤ x ∧
        (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * J.val) ↔ _
    rw [map_mul, Nat.cast_mul, mul_comm]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h w hw hd
      exact h w hw (dvd_mul_of_dvd_right hd _)
    · intro h w hw hd
      rcases w.prime.dvd_or_dvd hd with hd' | hd'
      · exact distinct_not_dvd (show v ≠ w from fun e => hv (e.symm ▸ hw)) hd'
      · exact h w hw hd'
  have hc : (bag S (x / (q v : ℝ))).card = ((bag S x).filter A).card := by
    refine Finset.card_bij (fun J _ => P * J) ?_ ?_ ?_
    · intro J hJ
      exact Finset.mem_filter.mpr ⟨(hmul J).mpr hJ, ⟨J.val, rfl⟩⟩
    · intro J _ J' _ he
      exact mul_left_cancel he
    · intro I hI
      obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hI
      have hd' : P ∣ I := nonZeroDivisors_dvd_iff_dvd_coe.mpr hd
      obtain ⟨J, rfl⟩ := hd'
      exact ⟨J, (hmul J).mp hi, rfl⟩
  have he : bag (insert v S) x = (bag S x).filter (fun I => ¬ A I) := by
    ext I
    simp only [mem_bag, Finset.mem_filter, Finset.forall_mem_insert, A]
    tauto
  rw [hc, he]
  exact Finset.card_filter_add_card_filter_not A

theorem scaled {S : Finset (PrimePlace K)} {c a : ℝ}
    (h : Tendsto (fun x : ℝ => ((bag S x).card : ℝ) / x) atTop (𝓝 c)) (ha : 0 < a) :
    Tendsto (fun x : ℝ => ((bag S (x/a)).card : ℝ) / x) atTop (𝓝 (c/a)) := by
  have hdiv : Tendsto (fun x : ℝ => x/a) atTop atTop := tendsto_id.atTop_div_const ha
  refine ((h.comp hdiv).div_const a).congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply, div_div, div_mul_cancel₀ _ ha.ne']

/-- Each deletion multiplies the positive limiting density by 1 - 1/q. -/
theorem density (S : Finset (PrimePlace K)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun x : ℝ => ((bag S x).card : ℝ) / x) atTop (𝓝 c) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨NumberField.dedekindZeta_residue K, NumberField.dedekindZeta_residue_pos K, ?_⟩
    simp_rw [empty_count]
    exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  | @insert v S hv ih =>
    obtain ⟨c, hc, h⟩ := ih
    have hq : (1 : ℝ) < q v := by
      exact_mod_cast (show 1 < q v from EulerBox.two_le_norm v)
    refine ⟨c - c / (q v : ℝ), sub_pos.mpr (div_lt_self hc hq), ?_⟩
    refine (h.sub (scaled h (zero_lt_one.trans hq))).congr' ?_
    filter_upwards with x
    have he : ((bag S x).card : ℝ) =
        ((bag S (x / (q v : ℝ))).card : ℝ) + ((bag (insert v S) x).card : ℝ) := by
      exact_mod_cast (card_insert S v hv x).symm
    rw [he, add_div]
    ring

end R07GL2.LitSym.IdealCount
end
