import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO01Artin.Spine.Cofinal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Capture

/-!
The nonprincipal Dirichlet family supplies the O01 holomorphy input
directly. For a cyclotomic upper field the missing characters of the
lower field give a genuine relative zeta product.

O01.TailProducts concerns lower fields outside the cyclotomic sector.
The general application retains those identities and requires separate
holomorphy for every factor without a finite nonprincipal Dirichlet product.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open NumberField TheEndOfRH
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.Infrastructure
open Secondgen.Admission.OddURH.SplitPNT
open scoped Classical

abbrev Nonprincipal := {a : WX03.Label // a.χ ≠ 1}

theorem nonprincipal_entire (a : Nonprincipal) : Differentiable ℂ a.val.value := by
  letI : NeZero a.val.q := a.val.nz
  exact DirichletCharacter.differentiable_LFunction a.property

def dirichletArtin : NativeArtinMeromorphicFamily where
  Object := Nonprincipal
  value a := a.val.value
  meromorphic a s _ := ((nonprincipal_entire a).analyticAt s).meromorphicAt

theorem dirichletArtinCX : O01.CX_ARTIN_HOLOMORPHY dirichletArtin := by
  intro a
  exact ⟨dirichletArtin.value a, nonprincipal_entire a, fun _ _ => rfl⟩

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem dirichletFactor (p : O01.ArtinProduct dirichletArtin K L) :
    PuncturedFactor K L :=
  p.factor dirichletArtinCX

section Cyclotomic

attribute [local instance] WX03.Cyclotomic.cyclotomicOverQ

variable {n : ℕ} [NeZero n]

/-- Every subgroup contains the principal character. A character in
its complement stays nonprincipal after passage to the conductor. -/
private def outside (X : Subgroup (DirichletCharacter ℂ n))
    (χ : {χ : DirichletCharacter ℂ n // χ ∉ X}) : Nonprincipal := by
  refine ⟨WX03.Label.ofPrimitive (WX03.Cyclotomic.factor χ.val), ?_⟩
  change χ.val.primitiveCharacter ≠ 1
  intro h
  have he := χ.val.changeLevel_primitiveCharacter
  rw [h, map_one] at he
  apply χ.property
  rw [← he]
  exact X.one_mem

/-- On the convergence half-plane, split the full character product
into the dual subgroup of the image field and its complement. This
uses no division by a zeta value and handles the empty complement. -/
theorem cyclotomicArtinProduct (f : K →ₐ[ℚ] CyclotomicField n ℚ) :
    O01.ArtinProduct dirichletArtin K (CyclotomicField n ℚ) := by
  letI : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  let X := WX03.Abelian.dual n (CyclotomicField n ℚ) f.fieldRange.fixingSubgroup
  let B := {χ : DirichletCharacter ℂ n // χ ∉ X}
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  refine ⟨Fintype.card B, fun i => outside X (e i), fun _ => 1, ?_⟩
  intro s hs
  have lower : WX03.Abelian.total X s = dedekindZeta K s :=
    (WX03.Abelian.factorization n (CyclotomicField n ℚ) f.fieldRange hs).trans
      (congrFun (WX03.Descent.zeta_congr f.equivFieldRange) s).symm
  have hprod : WX03.Abelian.total X s *
      (∏ χ : B, (WX03.Cyclotomic.factor χ.val).value s) = WX03.Cyclotomic.total n s :=
    Fintype.prod_subtype_mul_prod_subtype (fun χ => χ ∈ X)
      (fun χ => (WX03.Cyclotomic.factor χ).value s)
  rw [← WX03.Cyclotomic.factorization n (CyclotomicField n ℚ) hs, ← hprod, lower]
  apply congrArg (fun z : ℂ => dedekindZeta K s * z)
  simp only [pow_one]
  exact (Fintype.prod_equiv e (fun i => (WX03.Cyclotomic.factor (e i).val).value s)
    (fun χ => (WX03.Cyclotomic.factor χ.val).value s) (fun _ => rfl)).symm

theorem cyclotomicEntire (f : K →ₐ[ℚ] CyclotomicField n ℚ) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ s : ℂ, 1 < s.re →
      dedekindZeta (CyclotomicField n ℚ) s = dedekindZeta K s * q s :=
  (cyclotomicArtinProduct f).entire dirichletArtinCX

theorem cyclotomicFactor (f : K →ₐ[ℚ] CyclotomicField n ℚ) :
    PuncturedFactor K (CyclotomicField n ℚ) :=
  dirichletFactor (cyclotomicArtinProduct f)

theorem rationalCyclotomicFactor (m : ℕ) [NeZero m] :
    PuncturedFactor ℚ (CyclotomicField m ℚ) :=
  cyclotomicFactor (Algebra.ofId ℚ (CyclotomicField m ℚ))

end Cyclotomic

variable {A : NativeArtinMeromorphicFamily} {T : Tower}

theorem dirichletTailFactors (p : O01.TailProducts T dirichletArtin) :
    O01.TailFactors T :=
  O01.factors_of_artin p dirichletArtinCX

/-- Natural exponents keep the product entire. A signed Brauer
factorization would need a separate argument for cancellation of poles. -/
def DirichletAt (A : NativeArtinMeromorphicFamily) (i : A.Object) : Prop :=
  ∃ (r : ℕ) (u : Fin r → Nonprincipal) (e : Fin r → ℕ),
    ∀ s : ℂ, 1 < s.re → (∏ j, (u j).val.value s ^ e j) = A.value i s

theorem dirichletAt_single {i : A.Object} (a : Nonprincipal)
    (h : ∀ s : ℂ, 1 < s.re → a.val.value s = A.value i s) : DirichletAt A i := by
  refine ⟨1, fun _ => a, fun _ => 1, ?_⟩
  intro s hs
  rw [Fin.prod_univ_one, pow_one]
  exact h s hs

/-- This includes any genuinely nonabelian factors that have no such
Dirichlet presentation. Their entire extensions remain an input. -/
def ResidualArtin (A : NativeArtinMeromorphicFamily) : Prop :=
  ∀ i : A.Object, ¬ DirichletAt A i →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 1 < s.re → E s = A.value i s

theorem artinCX_of_residual (rest : ResidualArtin A) : O01.CX_ARTIN_HOLOMORPHY A := by
  intro i
  by_cases h : DirichletAt A i
  · obtain ⟨r, u, e, ha⟩ := h
    obtain ⟨E, hE, he⟩ := O01.entire_product dirichletArtinCX u e
    exact ⟨E, hE, fun s hs => (he s hs).trans (ha s hs)⟩
  · exact rest i h

theorem tailFactors_of_residual (p : O01.TailProducts T A) (rest : ResidualArtin A) :
    O01.TailFactors T :=
  O01.factors_of_artin p (artinCX_of_residual rest)

theorem towerBackground_of_residual
    (complete : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → Nonempty (FieldCompletion (T.stage j).K))
    (p : O01.TailProducts T A) (rest : ResidualArtin A) : TowerBackground T :=
  O01.tower_of_artin complete p (artinCX_of_residual rest)

end RHRedURH

end
