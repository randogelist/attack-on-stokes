import Mathlib

/-! ## Bilateral determinant filtration -/

open scoped BigOperators

namespace KTheta.DetRow

/-- Integer lower bounds for the order of elements of a commutative ring. -/
structure DepthFiltration (R : Type*) [CommRing R] where
  level : ℤ → AddSubgroup R
  antitone_level : Antitone level
  one_level : (1 : R) ∈ level 0
  mul_level : ∀ {i j : ℤ} {x y : R},
    x ∈ level i → y ∈ level j → x * y ∈ level (i + j)

private theorem sum_in_subgroup {R ι : Type*} [CommRing R] (S : AddSubgroup R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i, f i ∈ S) :
    (∑ i ∈ s, f i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using S.zero_mem
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using S.add_mem (hf a) ih

private theorem product_level {R ι : Type*} [CommRing R] (F : DepthFiltration R)
    (s : Finset ι) (f : ι → R) (c : ι → ℤ)
    (hf : ∀ i, f i ∈ F.level (c i)) :
    (∏ i ∈ s, f i) ∈ F.level (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using F.one_level
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using F.mul_level (hf a) ih

/-- The permutation uses each row and each column once. Integer doubling avoids rounding assumptions. -/
theorem permutation_budget {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (t : ι → ℤ) (c : ι → ι → ℤ)
    (hc : ∀ i j, t i + t j - 8 ≤ 2 * c i j) :
    (∑ i, t i) - 4 * (Fintype.card ι : ℤ) ≤ ∑ i, c (σ i) i := by
  classical
  have h : (∑ i, (t (σ i) + t i - 8)) ≤ ∑ i, 2 * c (σ i) i :=
    Finset.sum_le_sum (fun i _ => hc (σ i) i)
  have he : (∑ i, t (σ i)) = ∑ i, t i := Equiv.sum_comp σ t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, he, ← Finset.mul_sum] at h
  omega

/-- The signed Leibniz sum preserves the common depth of all its terms. -/
theorem determinant_level {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (F : DepthFiltration R) (M : Matrix ι ι R) (t : ι → ℤ) (c : ι → ι → ℤ)
    (hentry : ∀ i j, M i j ∈ F.level (c i j))
    (hc : ∀ i j, t i + t j - 8 ≤ 2 * c i j) :
    M.det ∈ F.level ((∑ i, t i) - 4 * (Fintype.card ι : ℤ)) := by
  classical
  rw [Matrix.det_apply']
  apply sum_in_subgroup
  intro σ
  have hprod := product_level F Finset.univ (fun i => M (σ i) i)
    (fun i => c (σ i) i) (fun i => hentry (σ i) i)
  have hterm : (∏ i, M (σ i) i) ∈ F.level ((∑ i, t i) - 4 * (Fintype.card ι : ℤ)) :=
    F.antitone_level (permutation_budget σ t c hc) hprod
  simpa only [zsmul_eq_mul] using
    (F.level ((∑ i, t i) - 4 * (Fintype.card ι : ℤ))).zsmul_mem hterm (Equiv.Perm.sign σ : ℤ)

/-- These are the additive-valuation laws used in the Gauss specialization. -/
structure OrderLaws (R : Type*) [CommRing R] where
  ord : R → WithTop ℤ
  ord_zero : ord 0 = ⊤
  ord_one : ord 1 = 0
  ord_neg : ∀ a, ord (-a) = ord a
  min_le_ord_add : ∀ a b, min (ord a) (ord b) ≤ ord (a + b)
  ord_mul : ∀ a b, ord (a * b) = ord a + ord b

private def filtrationOfOrder {R : Type*} [CommRing R] (v : OrderLaws R) :
    DepthFiltration R where
  level k := {
    carrier := {x | (k : WithTop ℤ) ≤ v.ord x}
    zero_mem' := by simp [v.ord_zero]
    add_mem' := by
      intro a b ha hb
      exact (le_min ha hb).trans (v.min_le_ord_add a b)
    neg_mem' := by
      intro a ha
      change (k : WithTop ℤ) ≤ v.ord (-a)
      rw [v.ord_neg]
      exact ha
  }
  antitone_level := by
    intro j k hjk x hx
    exact (WithTop.coe_le_coe.mpr hjk).trans hx
  one_level := by
    change ((0 : ℤ) : WithTop ℤ) ≤ v.ord 1
    simp [v.ord_one]
  mul_level := by
    intro i j x y hx hy
    change ((i + j : ℤ) : WithTop ℤ) ≤ v.ord (x * y)
    rw [WithTop.coe_add, v.ord_mul]
    exact add_le_add hx hy

/-- The ceiling of the average of two integral slot weights, less the weight-five loss. -/
def entryDepth (u v : ℤ) : ℤ := (u + v + 1) / 2 - 4

theorem gauss_determinant_bound {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (v : OrderLaws R) (M : Matrix ι ι R) (t : ι → ℤ)
    (hentry : ∀ i j, (entryDepth (t i) (t j) : WithTop ℤ) ≤ v.ord (M i j)) :
    (((∑ i, t i) - 4 * (Fintype.card ι : ℤ) : ℤ) : WithTop ℤ) ≤ v.ord M.det := by
  change M.det ∈ (filtrationOfOrder v).level ((∑ i, t i) - 4 * (Fintype.card ι : ℤ))
  apply determinant_level (filtrationOfOrder v) M t (fun i j => entryDepth (t i) (t j))
  · exact hentry
  · intro i j
    unfold entryDepth
    omega

end KTheta.DetRow

/-! ## Coefficientwise rational p-adic specialization -/

namespace KTheta.DetRow

open scoped BigOperators

/-- The rational p-adic depth condition includes zero at every threshold. -/
noncomputable def rationalDepth (p : ℕ) [Fact p.Prime] : DepthFiltration ℚ where
  level k := {
    carrier := {x | x = 0 ∨ k ≤ padicValRat p x}
    zero_mem' := Or.inl rfl
    add_mem' := by
      intro x y hx hy
      change x = 0 ∨ k ≤ padicValRat p x at hx
      change y = 0 ∨ k ≤ padicValRat p y at hy
      change x + y = 0 ∨ k ≤ padicValRat p (x + y)
      rcases hx with h | hx
      · simpa only [h, zero_add] using hy
      rcases hy with h | hy
      · right
        simpa only [h, add_zero] using hx
      by_cases hz : x + y = 0
      · exact Or.inl hz
      · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hz))
    neg_mem' := by
      intro x hx
      change x = 0 ∨ k ≤ padicValRat p x at hx
      change -x = 0 ∨ k ≤ padicValRat p (-x)
      simpa only [neg_eq_zero, padicValRat.neg] using hx
  }
  antitone_level := by
    intro i j hij x hx
    change x = 0 ∨ j ≤ padicValRat p x at hx
    change x = 0 ∨ i ≤ padicValRat p x
    exact hx.imp_right (fun h => hij.trans h)
  one_level := by
    change (1 : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p 1
    right
    simp
  mul_level := by
    intro i j x y hx hy
    change x = 0 ∨ i ≤ padicValRat p x at hx
    change y = 0 ∨ j ≤ padicValRat p y at hy
    change x * y = 0 ∨ i + j ≤ padicValRat p (x * y)
    by_cases hz : x * y = 0
    · exact Or.inl hz
    · have hx0 : x ≠ 0 := fun he => hz (by simp [he])
      have hy0 : y ≠ 0 := fun he => hz (by simp [he])
      right
      rw [padicValRat.mul hx0 hy0]
      exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

/-- Lift an additive depth filtration to all the coefficients of a polynomial. -/
noncomputable def coefficientDepth {R : Type*} [CommRing R] (F : DepthFiltration R) :
    DepthFiltration (Polynomial R) where
  level k := {
    carrier := {Q | ∀ m, Q.coeff m ∈ F.level k}
    zero_mem' := by intro m; simp
    add_mem' := by
      intro f g hf hg m
      simpa only [Polynomial.coeff_add] using (F.level k).add_mem (hf m) (hg m)
    neg_mem' := by
      intro f hf m
      simpa only [Polynomial.coeff_neg] using (F.level k).neg_mem (hf m)
  }
  antitone_level := by
    intro i j hij f hf m
    exact F.antitone_level hij (hf m)
  one_level := by
    intro m
    cases m with
    | zero => simpa only [Polynomial.coeff_one_zero] using F.one_level
    | succ m => simp [Polynomial.coeff_one]
  mul_level := by
    intro i j f g hf hg m
    rw [Polynomial.coeff_mul]
    apply sum_in_subgroup
    intro a
    exact F.mul_level (hf a.1) (hg a.2)

/-- Actual coefficientwise Gauss lower bound for a rational polynomial determinant. -/
theorem rational_polynomial_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (M : Matrix ι ι (Polynomial ℚ)) (t : ι → ℤ)
    (hentry : ∀ i j m, (M i j).coeff m = 0 ∨
      entryDepth (t i) (t j) ≤ padicValRat p ((M i j).coeff m)) :
    ∀ m, M.det.coeff m = 0 ∨
      (∑ i, t i) - 4 * (Fintype.card ι : ℤ) ≤ padicValRat p (M.det.coeff m) := by
  change M.det ∈ (coefficientDepth (rationalDepth p)).level
    ((∑ i, t i) - 4 * (Fintype.card ι : ℤ))
  apply determinant_level (coefficientDepth (rationalDepth p)) M t
    (fun i j => entryDepth (t i) (t j))
  · exact hentry
  · intro i j
    unfold entryDepth
    omega

end KTheta.DetRow
