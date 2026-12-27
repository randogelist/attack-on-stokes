import LihWang.WX02.Spine.Extraction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
§43.1. Choose one coordinate at a time in increasing order of the number
of free columns. The constant term and the quadratic term bracket the
solution. Once the univariate factors are supplied, derivatives at one
and zero give the mass and coefficient identities for Extraction.
-/

noncomputable section
namespace LihWang.WX02
open Finset

def tiltMass (r : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (r + 1), a k * y ^ k

def MeanOne (r : ℕ) (a : ℕ → ℝ) (y : ℝ) : Prop :=
  (∑ k ∈ range (r + 1), (k : ℝ) * a k * y ^ k) = tiltMass r a y

private def balanceTail (r : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ k ∈ range r, (k : ℝ) * a (k + 1) * y ^ (k + 1)

private theorem meanOne_iff (r : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    MeanOne r a y ↔ balanceTail r a y = a 0 := by
  have h : (∑ k ∈ range (r + 1), (k : ℝ) * a k * y ^ k) - tiltMass r a y =
      balanceTail r a y - a 0 := by
    unfold tiltMass balanceTail
    rw [← sum_sub_distrib, sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_sub, ← sub_eq_add_neg]
    apply congrArg (fun t : ℝ => t - a 0)
    refine sum_congr rfl ?_
    intro k _
    push_cast
    ring
  unfold MeanOne
  rw [← sub_eq_zero, h, sub_eq_zero]

/-- Every polynomial with strictly positive coefficients through degree r
has exactly one positive tilt making its normalized exponent mean one. -/
theorem existsUnique_meanOne {r : ℕ} {a : ℕ → ℝ}
    (hr : 2 ≤ r) (ha : ∀ k ≤ r, 0 < a k) :
    ∃! y : ℝ, 0 < y ∧ MeanOne r a y := by
  have ha₀ := ha 0 (Nat.zero_le r)
  have ha₂ := ha 2 hr
  have hm : StrictMonoOn (balanceTail r a) (Set.Ici 0) := by
    intro u hu v _ huv
    have hu' : 0 ≤ u := hu
    unfold balanceTail
    apply sum_lt_sum
    · intro k hk
      have hk' := ha (k + 1) (mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' huv.le _) (by positivity)
    · refine ⟨1, mem_range.mpr hr, ?_⟩
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu' (by decide : 1 + 1 ≠ (0 : ℕ)))
        (mul_pos (by norm_num) ha₂)
  have hc : Continuous (balanceTail r a) := by
    unfold balanceTail
    exact continuous_finsetSum
      (f := fun (k : ℕ) (y : ℝ) => (k : ℝ) * a (k + 1) * y ^ (k + 1))
      (range r) (fun k _ => continuous_const.mul (continuous_id.pow (k + 1)))
  have hz : balanceTail r a 0 = 0 := by simp [balanceTail]
  let b := a 0 / a 2 + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (div_pos ha₀ ha₂).le
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hb' : a 0 ≤ balanceTail r a b := by
    have hd : a 0 / a 2 ≤ b := le_add_of_nonneg_right zero_le_one
    have he : b ≤ b ^ 2 := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hb₀
    calc
      a 0 ≤ b ^ 2 * a 2 := (div_le_iff₀ ha₂).mp (hd.trans he)
      _ = ((1 : ℕ) : ℝ) * a (1 + 1) * b ^ (1 + 1 : ℕ) := by norm_num <;> ring
      _ ≤ balanceTail r a b := by
        unfold balanceTail
        refine single_le_sum (f := fun k : ℕ => (k : ℝ) * a (k + 1) * b ^ (k + 1)) ?_
          (mem_range.mpr (show 1 < r from hr))
        intro k hk
        have hk' := ha (k + 1) (mem_range.mp hk)
        positivity
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hb₀ hc.continuousOn
    (show a 0 ∈ Set.Icc (balanceTail r a 0) (balanceTail r a b) from
      ⟨hz.trans_le ha₀.le, hb'⟩)
  have hy' : 0 < y := hy.1.lt_of_ne (by
    intro h
    subst y
    exact ha₀.ne (hz.symm.trans he))
  refine ⟨y, ⟨hy', (meanOne_iff r a y).mpr he⟩, ?_⟩
  intro z hz'
  exact hm.injOn hz'.1.le hy'.le (((meanOne_iff r a z).mp hz'.2).trans he.symm)

/-- At column j the exponent runs from 0 to j.val + 1. Its coefficients
may depend on all preceding tilts. No positivity is needed outside the
positive orthant, or for the initial column whose tilt is fixed to one. -/
structure StagePolynomials (n : ℕ) where
  coeff : Fin n → (Fin n → ℝ) → ℕ → ℝ
  positive : ∀ (j : Fin n) (y : Fin n → ℝ), 0 < j.val → (∀ i, 0 < y i) →
    ∀ k ≤ j.val + 1, 0 < coeff j y k
  depends : ∀ (j : Fin n) (y z : Fin n → ℝ),
    (∀ i : Fin n, i.val < j.val → y i = z i) → coeff j y = coeff j z

namespace StagePolynomials
variable {n : ℕ} (P : StagePolynomials n)

def Balanced (y : Fin n → ℝ) (j : Fin n) : Prop :=
  (j.val = 0 → y j = 1) ∧ (0 < j.val → MeanOne (j.val + 1) (P.coeff j y) (y j))

/-- One vector realizes all the stage constraints simultaneously. -/
theorem exists_tilt :
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧ ∀ j, P.Balanced y j := by
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧ ∀ j : Fin n, j.val < m → P.Balanced y j := by
    induction m with
    | zero => exact ⟨fun _ => 1, fun _ => zero_lt_one, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨y, hy, old⟩ := ih (by omega)
      let j : Fin n := ⟨m, hm⟩
      have hj : j.val = m := rfl
      obtain ⟨t, ht, ht₀, ht₁⟩ : ∃ t : ℝ, 0 < t ∧ (m = 0 → t = 1) ∧
          (0 < m → MeanOne (m + 1) (P.coeff j y) t) := by
        by_cases h : m = 0
        · exact ⟨1, zero_lt_one, fun _ => rfl, fun h' => by omega⟩
        · have hp : 0 < j.val := by omega
          obtain ⟨t, ⟨ht, he⟩, _⟩ := existsUnique_meanOne (by omega : 2 ≤ j.val + 1)
            (P.positive j y hp hy)
          exact ⟨t, ht, fun h' => (h h').elim, fun _ => he⟩
      let z : Fin n → ℝ := fun i => if i.val = m then t else y i
      have same (i : Fin n) (hi : i.val < m) : z i = y i := if_neg hi.ne
      have agree (i : Fin n) (hi : i.val ≤ m) : P.coeff i z = P.coeff i y :=
        P.depends i z y (fun k hk => same k (hk.trans_le hi))
      refine ⟨z, ?_, ?_⟩
      · intro i
        dsimp [z]
        split_ifs
        · exact ht
        · exact hy i
      · intro i hi
        unfold Balanced
        rw [agree i (by omega)]
        by_cases h : i.val = m
        · have hij : i = j := Fin.ext h
          subst i
          have hz : z j = t := if_pos hj
          rw [hz, hj]
          exact ⟨ht₀, ht₁⟩
        · have hi' : i.val < m := by omega
          rw [same i hi']
          exact old i hi'
  obtain ⟨y, hy, h⟩ := aux n le_rfl
  exact ⟨y, hy, fun j => h j j.isLt⟩

end StagePolynomials

/-- Polynomial factorization after scaling the current variable by z. -/
def BernoulliFactors (r : ℕ) (a : ℕ → ℝ) (y : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ z : ℝ, (∑ k ∈ range (r + 1), a k * y ^ k * z ^ k) =
    tiltMass r a y * ∏ i ∈ range r, (1 - x i + x i * z)

private theorem balance_deriv_eq {f : ℝ → ℝ} {d e z : ℝ}
    (h : HasDerivAt f d z) (he : d = e) : HasDerivAt f e z := by
  rw [← he]
  exact h

namespace BernoulliFactors
variable {r : ℕ} {a x : ℕ → ℝ} {y : ℝ}

private theorem differentiate (hf : BernoulliFactors r a y x) (z : ℝ)
    (hn : ∀ i ∈ range r, 1 - x i + x i * z ≠ 0) :
    (∑ k ∈ range (r + 1), (k : ℝ) * a k * y ^ k * z ^ (k - 1)) =
      tiltMass r a y * ((∏ i ∈ range r, (1 - x i + x i * z)) *
        ∑ i ∈ range r, x i / (1 - x i + x i * z)) := by
  have hi : HasDerivAt (fun t : ℝ => t) 1 z := hasDerivAt_id z
  have hd : HasDerivAt (fun t : ℝ => ∑ k ∈ range (r + 1), a k * y ^ k * t ^ k)
      (∑ k ∈ range (r + 1), (k : ℝ) * a k * y ^ k * z ^ (k - 1)) z := by
    refine HasDerivAt.fun_sum (u := range (r + 1))
      (A := fun k t => a k * y ^ k * t ^ k)
      (A' := fun k => (k : ℝ) * a k * y ^ k * z ^ (k - 1)) ?_
    intro k _
    exact balance_deriv_eq ((hi.pow k).const_mul (a k * y ^ k)) (by ring)
  have hl (i : ℕ) (_ : i ∈ range r) :
      HasDerivAt (fun t : ℝ => 1 - x i + x i * t) (x i) z := by
    exact (show HasDerivAt (fun t : ℝ => x i * t) (x i) z from
      hasDerivAt_const_mul (x i)).const_add (1 - x i)
  have hp : HasDerivAt (fun t : ℝ => ∏ i ∈ range r, (1 - x i + x i * t))
      ((∏ i ∈ range r, (1 - x i + x i * z)) *
        ∑ i ∈ range r, x i / (1 - x i + x i * z)) z := by
    refine balance_deriv_eq (HasDerivAt.fun_finsetProd (u := range r)
      (f := fun i t => 1 - x i + x i * t) (f' := x) hl) ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro i hi'
    rw [smul_eq_mul, ← Finset.mul_prod_erase (range r) (fun j => 1 - x j + x j * z) hi']
    have cancel (b P u : ℝ) (hb : b ≠ 0) : P * u = (b * P) * (u / b) := by
      rw [mul_comm b P, mul_assoc, mul_comm b (u / b), div_mul_cancel₀ _ hb]
    exact cancel _ _ _ (hn i hi')
  have he : (fun t : ℝ => ∑ k ∈ range (r + 1), a k * y ^ k * t ^ k) =
      (fun t : ℝ => tiltMass r a y * ∏ i ∈ range r, (1 - x i + x i * t)) :=
    funext hf
  rw [he] at hd
  exact hd.unique (hp.const_mul (tiltMass r a y))

/-- Differentiating at one transfers the mean constraint to the factors. -/
theorem unitMass (hf : BernoulliFactors r a y x) (hm : MeanOne r a y)
    (hp : 0 < tiltMass r a y) : ∑ i ∈ range r, x i = 1 := by
  have he := hf.differentiate 1 (by intro i _; simp)
  simp only [one_pow, mul_one, sub_add_cancel, Finset.prod_const_one, one_mul, div_one] at he
  unfold MeanOne at hm
  rw [hm] at he
  exact mul_left_cancel₀ hp.ne' (he.symm.trans (mul_one _).symm)

/-- Differentiating at zero isolates the coefficient of degree one. -/
theorem linear (hf : BernoulliFactors r a y x) (hr : 0 < r)
    (hx : ∀ i ∈ range r, x i < 1) :
    a 1 * y = tiltMass r a y * oneSuccess r x := by
  have he := hf.differentiate 0 (by
    intro i hi
    rw [mul_zero, add_zero]
    exact (sub_pos.mpr (hx i hi)).ne')
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega : 1 < r + 1))] at he
  · simpa [oneSuccess] using he
  · intro k _ hne
    by_cases h : k = 0
    · simp [h]
    · rw [zero_pow (by omega : k - 1 ≠ 0), mul_zero]

end BernoulliFactors

private theorem balance_tiltProduct_step {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    tiltProduct y (j.val + 1) = tiltProduct y j.val * y j := by
  have h (i : Fin n) : (if i.val < j.val + 1 then y i else 1) =
      (if i.val < j.val then y i else 1) * (if i = j then y j else 1) := by
    by_cases hij : i = j
    · subst i
      simp
    · have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rw [if_neg hij, mul_one]
      by_cases hlt : i.val < j.val
      · rw [if_pos (by omega : i.val < j.val + 1), if_pos hlt]
      · rw [if_neg (by omega : ¬ i.val < j.val + 1), if_neg hlt]
  have hs : (∏ i : Fin n, if i = j then y j else 1) = y j := by
    rw [prod_eq_single_of_mem j (mem_univ j)]
    · rw [if_pos rfl]
    · intro i _ hij
      exact if_neg hij
  unfold tiltProduct
  simp only [h, Finset.prod_mul_distrib, hs]

namespace StagePolynomials
variable {n : ℕ} (P : StagePolynomials n)

/-- What remains to be supplied by the matrix polynomial. The two
normalizations identify its value and its coefficient of degree one
before dividing by the product of the free tilts. -/
structure Factored (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (x : ℕ → ℕ → ℝ) : Prop where
  interior : ∀ (j : Fin n), 0 < j.val → ∀ i ∈ range (j.val + 1),
    0 < x (j.val + 1) i ∧ x (j.val + 1) i < 1
  factors : ∀ (j : Fin n), 0 < j.val →
    BernoulliFactors (j.val + 1) (P.coeff j y) (y j) (x (j.val + 1))
  value : ∀ (j : Fin n), 0 < j.val →
    tiltMass (j.val + 1) (P.coeff j y) (y j) =
      rawStage A y (j.val + 1) * tiltProduct y (j.val + 1)
  linear : ∀ (j : Fin n), 0 < j.val →
    P.coeff j y 1 = rawStage A y j.val * tiltProduct y j.val

/-- Construct Extraction from univariate factorizations. Neither mean-one
constraints nor the one-success probability identities are assumed. -/
theorem exists_extraction {A : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → ∃ x, P.Factored A y x) :
    Nonempty (Extraction A) := by
  obtain ⟨y, hy, hb⟩ := P.exists_tilt
  obtain ⟨x, h⟩ := hf y hy
  have aux (m : ℕ) (hm : 0 < m) (hmn : m < n) :
      (∀ i ∈ range (m + 1), 0 < x (m + 1) i ∧ x (m + 1) i < 1) ∧
      (∑ i ∈ range (m + 1), x (m + 1) i) = 1 ∧
      rawStage A y m = oneSuccess (m + 1) (x (m + 1)) * rawStage A y (m + 1) := by
    let j : Fin n := ⟨m, hmn⟩
    have hj : 0 < j.val := hm
    have hpos : 0 < tiltMass (j.val + 1) (P.coeff j y) (y j) := by
      unfold tiltMass
      refine sum_pos ?_ ⟨0, mem_range.mpr (by omega)⟩
      intro k hk
      exact mul_pos (P.positive j y hj hy k (Nat.le_of_lt_succ (mem_range.mp hk)))
        (pow_pos (hy j) k)
    have hf' := h.factors j hj
    refine ⟨h.interior j hj, hf'.unitMass ((hb j).2 hj) hpos, ?_⟩
    apply mul_right_cancel₀ (tiltProduct_pos hy (m + 1)).ne'
    have ht : tiltProduct y (m + 1) = tiltProduct y m * y j :=
      balance_tiltProduct_step y j
    calc
      rawStage A y m * tiltProduct y (m + 1) = P.coeff j y 1 * y j := by
        rw [ht, ← mul_assoc, h.linear j hj]
      _ = tiltMass (j.val + 1) (P.coeff j y) (y j) * oneSuccess (m + 1) (x (m + 1)) :=
        hf'.linear (Nat.succ_pos _) (fun i hi => (h.interior j hj i hi).2)
      _ = _ := by
        rw [h.value j hj]
        change (rawStage A y (m + 1) * tiltProduct y (m + 1)) * _ = _
        ring
  have full (r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
      (∀ i ∈ range r, 0 < x r i ∧ x r i < 1) ∧ (∑ i ∈ range r, x r i) = 1 ∧
      rawStage A y (r - 1) = oneSuccess r (x r) * rawStage A y r := by
    cases r with
    | zero => omega
    | succ m => exact aux m (by omega) (by omega)
  exact ⟨⟨y, hy, x, fun r hr hn => (full r hr hn).1,
    fun r hr hn => (full r hr hn).2.1, fun r hr hn => (full r hr hn).2.2⟩⟩

end StagePolynomials
end LihWang.WX02
end
