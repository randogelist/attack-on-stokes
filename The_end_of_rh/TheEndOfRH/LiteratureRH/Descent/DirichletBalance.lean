import TheEndOfRH.LiteratureRH.Descent.PoleBalance
import TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DirichletBalance
open Filter ProviderRH08Dirichlet DirichletCharacter PoleBalance
open scoped Topology Classical

def pole (D : Label) : ℤ := if D.χ = 1 then 1 else 0

theorem order (D : Label) : HasOrder (fun x : ℝ => value D x) (pole D) := by
  letI := D.positive
  by_cases h : D.χ = 1
  · have hp : pole D = 1 := by simp [pole, h]
    rw [hp]
    refine ⟨LFunctionTrivChar₁ D.q 1, LFunctionTrivChar₁_apply_one_ne_zero _, ?_⟩
    have hc : ContinuousAt (LFunctionTrivChar₁ D.q) 1 :=
      (differentiable_LFunctionTrivChar₁ D.q).continuous.continuousAt
    refine (hc.tendsto.comp PoleBalance.right).congr' ?_
    filter_upwards [dx_ne] with x hx
    have hn : (x : ℂ) ≠ 1 := fun e => hx (sub_eq_zero.mpr e)
    simp only [Function.comp_apply, LFunctionTrivChar₁, Function.update_of_ne hn,
      LFunctionTrivChar, value, h, dx, zpow_one]
  · have hp : pole D = 0 := by simp [pole, h]
    rw [hp]
    refine ⟨LFunction D.χ 1, LFunction_apply_one_ne_zero h, ?_⟩
    have hc : ContinuousAt (LFunction D.χ) 1 :=
      (differentiable_LFunction h).continuous.continuousAt
    simpa only [value, zpow_zero, one_mul, Function.comp_def] using
      hc.tendsto.comp PoleBalance.right

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Only the positive real germ is needed. The exponents need not be effective. -/
theorem signed (D : Fin n → Label) (e : Fin n → ℤ)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      NumberField.dedekindZeta K x = ∏ i, value (D i) x ^ e i) :
    ∑ i, pole (D i) * e i = 1 :=
  balance (K := K) (fun i x => value (D i) x) (fun i => pole (D i)) e
    (fun i => order (D i)) h

theorem active (D : Fin n → Label) (e : Fin n → ℤ)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      NumberField.dedekindZeta K x = ∏ i, value (D i) x ^ e i) :
    ∃ i, (D i).χ = 1 ∧ 0 < e i := by
  by_contra! hnone
  have hn : ∑ i, pole (D i) * e i ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : (D i).χ = 1
    · simpa only [pole, if_pos hi, one_mul] using hnone i hi
    · simp [pole, hi]
  rw [signed (K := K) D e h] at hn
  exact one_pos.not_ge hn

theorem original (P : DedekindSignedProducts.Factors K) :
    ∑ i, pole (P.D i) * P.a i = 1 := by
  apply signed (K := K)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact P.agreement (x : ℂ) (by simpa using (show 1 < x from hx))

theorem netSum (P : DedekindSignedProducts.Factors K) :
    ∑ i, pole (P.D i) * ArtinDirichletProduct.net P.a P.key i = 1 := by
  apply signed (K := K)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have he := (DedekindSignedProducts.continuation P).euler_agreement (x : ℂ)
    (by simpa using (show 1 < x from hx))
  refine he.symm.trans ?_
  change (∏ i, value (P.D i) x ^ (ArtinDirichletProduct.net P.a P.key i).toNat) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, Int.toNat_of_nonneg (P.pos i)]

#print axioms netSum
#print axioms order
#print axioms signed
#print axioms active
#print axioms original
end TheEndOfRH.LiteratureRH.Descent.DirichletBalance
