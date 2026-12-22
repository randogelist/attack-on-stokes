import TheEndOfRH.LiteratureRH.Descent.DirichletBalance
import TheEndOfRH.LiteratureRH.Descent.UnitaryTwists

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.TwistBalance
open Filter PoleBalance ProviderRH08Dirichlet UnitaryTwists DirichletCharacter
open scoped Topology Classical

/-- At the boundary point 1 - iu only trivial characters of frequency u can contribute. -/
def mass (D : Label) (t u : ℝ) : ℤ :=
  if t = u then DirichletBalance.pole D else 0

theorem single (D : Label) (t u : ℝ) :
    HasOrder (fun x : ℝ => value D (shift (t-u) x)) (mass D t u) := by
  letI := D.positive
  by_cases he : t = u
  · subst t
    simpa [mass, shift] using DirichletBalance.order D
  have hn : shift (t-u) 1 ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    apply he
    apply sub_eq_zero.mp
    simpa [shift, Complex.mul_I_im] using him
  have hc : ContinuousAt (value D) (shift (t-u) 1) :=
    (differentiableAt_LFunction D.χ _ (.inl hn)).continuousAt
  have hne : value D (shift (t-u) 1) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re D.χ (.inr hn) (by simp)
  have ht : Tendsto (fun x : ℝ => shift (t-u) x) (𝓝[>] (1 : ℝ))
      (𝓝 (shift (t-u) 1)) := by
    unfold shift
    exact PoleBalance.right.add_const _
  refine ⟨_, hne, ?_⟩
  rw [show mass D t u = 0 by simp [mass, he]]
  simpa only [zpow_zero, one_mul, Function.comp_def] using hc.tendsto.comp ht

variable {n : ℕ}

theorem dedekind {K : Type} [Field K] [NumberField K]
    (D : Fin n → Label) (t : Fin n → ℝ) (e : Fin n → ℤ)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), NumberField.dedekindZeta K x =
      ∏ i, value (D i) (shift (t i) x) ^ e i) :
    ∑ i, mass (D i) (t i) 0 * e i = 1 := by
  apply PoleBalance.balance (K := K) (fun i (x : ℝ) => value (D i) (shift (t i) x))
    (fun i => mass (D i) (t i) 0) e
  · intro i
    simpa only [sub_zero] using single (D i) (t i) 0
  · exact h

theorem principal {K : Type} [Field K] [NumberField K]
    (D : Fin n → Label) (t : Fin n → ℝ) (e : Fin n → ℤ)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), NumberField.dedekindZeta K x =
      ∏ i, value (D i) (shift (t i) x) ^ e i) :
    ∃ i, t i = 0 ∧ (D i).χ = 1 ∧ 0 < e i := by
  by_contra! hnone
  have hn : ∑ i, mass (D i) (t i) 0 * e i ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases ht : t i = 0
    · by_cases hi : (D i).χ = 1
      · simpa [mass, DirichletBalance.pole, ht, hi] using hnone i ht hi
      · simp [mass, DirichletBalance.pole, ht, hi]
    · simp [mass, ht]
  rw [dedekind (K := K) D t e h] at hn
  exact one_pos.not_ge hn

/-- A signed product identity determines the full vertical distribution of principal poles. -/
theorem vertical (D : Fin n → Label) (t : Fin n → ℝ) (e : Fin n → ℤ)
    (A : Label) (a : ℝ)
    (h : ∀ s : ℂ, 1 < s.re →
      value A (shift a s) = ∏ i, value (D i) (shift (t i) s) ^ e i) (u : ℝ) :
    ∑ i, mass (D i) (t i) u * e i = mass A a u := by
  have hv (r : ℝ) (x : ℂ) : shift r (shift (-u) x) = shift (r-u) x := by
    simp only [shift, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  have he : (fun x : ℝ => value A (shift (a-u) x)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun x => ∏ i, value (D i) (shift (t i-u) x) ^ e i) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [hv] using h (shift (-u) x) (by simpa using (show 1 < x from hx))
  exact (product (fun i (x : ℝ) => value (D i) (shift (t i-u) x))
    (fun i => mass (D i) (t i) u) e (fun i => single (D i) (t i) u)
    Finset.univ).unique ((single A a u).congr he)

#print axioms single
#print axioms principal
#print axioms vertical
end TheEndOfRH.LiteratureRH.Descent.TwistBalance
