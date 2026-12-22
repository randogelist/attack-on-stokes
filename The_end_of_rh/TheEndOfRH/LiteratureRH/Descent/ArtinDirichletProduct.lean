import TheEndOfRH.LiteratureRH.Descent.ProviderRH08Dirichlet
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinDirichletProduct
open LanglandsAssembly ProviderRH08Dirichlet

variable {n : ℕ}

private theorem sumPower (z : ℂ) (hz : z ≠ 0) (a : Fin n → ℤ)
    (S : Finset (Fin n)) :
    z ^ (∑ i ∈ S, a i) = ∏ i ∈ S, z ^ (a i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hz, ih]

def net (a : Fin n → ℤ) (key : Fin n → Fin n) (j : Fin n) : ℤ :=
  ∑ i, if key i = j then a i else 0

theorem regroup (a : Fin n → ℤ) (key : Fin n → Fin n) (z : Fin n → ℂ)
    (nz : ∀ i, z i ≠ 0) (same : ∀ i, z i = z (key i))
    (pos : ∀ j, 0 ≤ net a key j) :
    (∏ j, z j ^ (net a key j).toNat) = ∏ i, z i ^ (a i) := by
  calc
    _ = ∏ j, ∏ i, z j ^ (if key i = j then a i else 0) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← sumPower (z j) (nz j) (fun i => if key i = j then a i else 0)]
      change z j ^ (net a key j).toNat = z j ^ (net a key j)
      exact (zpow_natCast (z j) (net a key j).toNat).symm.trans
        (congrArg (fun k : ℤ => z j ^ k) (Int.toNat_of_nonneg (pos j)))
    _ = _ := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_eq_single (key i)]
      · rw [if_pos (rfl : key i = key i), ← same i]
      · intro j _ hj
        rw [if_neg (Ne.symm hj), zpow_zero]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim

structure Data (f : ℂ → ℂ) where
  count : ℕ
  D : Fin count → Label
  a : Fin count → ℤ
  key : Fin count → Fin count
  same : ∀ i (s : ℂ), 1 < s.re → value (D i) s = value (D (key i)) s
  pos : ∀ j, 0 ≤ net a key j
  principal : ∀ j, (D j).χ = 1 → net a key j = 0
  agreement : ∀ s : ℂ, 1 < s.re → f s = ∏ i, value (D i) s ^ (a i)

variable {f : ℂ → ℂ}

def continuation (P : Data f) (s : ℂ) : ℂ :=
  ∏ j, value (P.D j) s ^ (net P.a P.key j).toNat

theorem entire (P : Data f) : Differentiable ℂ (continuation P) := by
  unfold continuation
  refine Differentiable.fun_finsetProd (fun j _ => ?_)
  letI := (P.D j).positive
  by_cases h : (P.D j).χ = 1
  · simp only [P.principal j h, Int.toNat_zero, pow_zero]
    fun_prop
  · have hd : Differentiable ℂ (value (P.D j)) :=
      DirichletCharacter.differentiable_LFunction h
    fun_prop

theorem agreement (P : Data f) (s : ℂ) (hs : 1 < s.re) : continuation P s = f s := by
  rw [P.agreement s hs]
  apply regroup P.a P.key (fun i => value (P.D i) s) _ (fun i => P.same i s hs) P.pos
  intro i
  letI := (P.D i).positive
  have hn : s ≠ 1 := by intro he; rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (P.D i).χ (.inr hn) hs.le

theorem literal {A : ArtinHolomorphyData} (w : ∃ L, A.irreducibleNontrivial L)
    (p : ∀ L, A.irreducibleNontrivial L → Nonempty (Data (A.eulerValue L))) :
    CX_RH08 A := by
  refine ⟨w, ?_⟩
  intro L hL
  obtain ⟨P⟩ := p L hL
  exact ⟨continuation P, entire P, agreement P⟩

#print axioms regroup
#print axioms entire
#print axioms literal
end TheEndOfRH.LiteratureRH.Descent.ArtinDirichletProduct
