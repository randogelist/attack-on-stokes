import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SubfieldLocal

/-!
# WX-03. Dedekind continuations indexed by character subgroups

Every subgroup of the characters at a positive level gives the literal
zeta function of the corresponding intermediate field. Each character
is evaluated at its own conductor. The subgroup can be noncyclic.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Abelian

open NumberField TheEndOfRH IsCyclotomicExtension.Rat
open scoped Classical

section Products

variable {n : ℕ} [NeZero n] (X : Subgroup (DirichletCharacter ℂ n))

def total (s : ℂ) : ℂ := ∏ χ : X, (Cyclotomic.factor χ.val).value s

def listing : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm

theorem listed_product (s : ℂ) :
    total X s = ∏ j, (Cyclotomic.factor (listing X j).val).value s := by
  symm
  exact Fintype.prod_equiv (listing X) (fun j => (Cyclotomic.factor (listing X j).val).value s)
    (fun χ => (Cyclotomic.factor χ.val).value s) (fun _ => rfl)

theorem regular : DifferentiableOn ℂ (total X) ({1}ᶜ : Set ℂ) := by
  unfold total
  exact DifferentiableOn.fun_finsetProd fun χ _ => Cyclotomic.regular (Cyclotomic.factor χ.val)

end Products

section Fields

variable (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {n} ℚ K] [IsAbelianGalois ℚ K] (F : IntermediateField ℚ K)

theorem factorization {s : ℂ} (hs : 1 < s.re) :
    total (dual n K F.fixingSubgroup) s = dedekindZeta F s := by
  let Y := dual n K F.fixingSubgroup
  have ht : HasProd (fun p => ∏ χ : Y, Cyclotomic.localTerm χ.val s p) (total Y s) :=
    hasProd_prod (s := Finset.univ) (f := fun χ : Y => Cyclotomic.localTerm χ.val s)
      (a := fun χ => (Cyclotomic.factor χ.val).value s) (fun χ _ => Cyclotomic.factor_euler χ.val hs)
  have he : (fun p => ∏ χ : Y, Cyclotomic.localTerm χ.val s p) =
      fun p => Cyclotomic.block F p s := funext fun p => local_identity n K p F s
  rw [he] at ht
  -- The intermediate field and the number-field Euler product can use
  -- different presentations of the unique rational algebra structure.
  have changeAlg {a b : Algebra ℚ F} (h : @IsGalois ℚ _ F _ a) : @IsGalois ℚ _ F _ b := by
    rwa [Subsingleton.elim b a]
  have hF := IsAbelianGalois.of_algHom F.val
  exact ht.unique (@Cyclotomic.grouped_euler F _ _ (changeAlg hF.toIsGalois) s hs)

def continuation : DedekindContinuation F where
  value := total (dual n K F.fixingSubgroup)
  holomorphic := regular _
  euler_agreement := fun _ hs => factorization n K F hs

theorem any_continuation (D : DedekindContinuation F) {s : ℂ} (hs : InCriticalStrip s) :
    D.value s = total (dual n K F.fixingSubgroup) s :=
  D.eq_of_strip (continuation n K F) hs

theorem field_product (Y : Subgroup (DirichletCharacter ℂ n)) :
    ∃ E : IntermediateField ℚ K,
      (continuation n K E).value = total Y ∧ Module.finrank ℚ E = Nat.card Y := by
  let E := (intermediateFieldEquivSubgroupChar n K ℂ).symm Y
  have he : intermediateFieldEquivSubgroupChar n K ℂ E = Y :=
    (intermediateFieldEquivSubgroupChar n K ℂ).apply_symm_apply Y
  have hh : dual n K E.fixingSubgroup = Y := by
    apply SetLike.ext
    intro χ
    rw [← he, dual, mem_subgroupGalEquivSubgroupChar_iff,
      mem_intermediateFieldEquivSubgroupChar_iff]
  refine ⟨E, congrArg total hh, ?_⟩
  rw [← card_intermediateFieldEquivSubgroupChar n K ℂ E, he]

end Fields

attribute [local instance] Cyclotomic.cyclotomicOverQ

variable {n : ℕ} [NeZero n] (X : Subgroup (DirichletCharacter ℂ n))

theorem is_literal : IsDedekindValue (total X) := by
  let _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  obtain ⟨E, he, _⟩ := field_product n (CyclotomicField n ℚ) X
  exact ⟨E, inferInstance, inferInstance, continuation n (CyclotomicField n ℚ) E, he⟩

def literal : LiteralDedekindValue := ⟨total X, is_literal X⟩

end Secondgen.Admission.OddURH.WX03.Abelian

end
