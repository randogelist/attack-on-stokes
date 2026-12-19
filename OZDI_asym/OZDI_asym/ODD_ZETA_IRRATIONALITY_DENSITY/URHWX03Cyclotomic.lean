import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Characters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Splitting
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# WX-03. A literal Dedekind product over the rational base

All characters of a common positive level n, evaluated at their individual
conductors, give the zeta function of the full cyclotomic field. This
provides both a continuation and a containing product for any primitive
Dirichlet factor. No arithmetic premise about the selected family is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Cyclotomic

open NumberField TheEndOfRH
open scoped Classical

variable {n : ℕ} [NeZero n]

def factor (χ : DirichletCharacter ℂ n) : PrimitiveDirichletFactor :=
  ⟨χ.conductor, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

private theorem factor_ext {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ n)
    (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive) (h : m = n)
    (he : DirichletCharacter.changeLevel h.dvd ψ = χ) :
    (⟨m, inferInstance, ψ, hψ⟩ : PrimitiveDirichletFactor) = ⟨n, inferInstance, χ, hχ⟩ := by
  subst m
  rw [DirichletCharacter.changeLevel_self] at he
  subst ψ
  rfl

/-- Equality of the actual objects, including their dependent conductor. -/
theorem factor_of_primitive (χ : DirichletCharacter ℂ n) (hχ : χ.IsPrimitive) :
    factor χ = ⟨n, inferInstance, χ, hχ⟩ := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact factor_ext χ.primitiveCharacter χ χ.primitiveCharacter_isPrimitive hχ
    ((DirichletCharacter.isPrimitive_def χ).mp hχ) χ.changeLevel_primitiveCharacter

theorem regular (d : PrimitiveDirichletFactor) :
    DifferentiableOn ℂ d.value ({1}ᶜ : Set ℂ) := by
  let _ : NeZero d.modulus := d.nonzero
  change DifferentiableOn ℂ d.character.LFunction _
  exact fun s hs => (d.character.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt

def localTerm (χ : DirichletCharacter ℂ n) (s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 - χ.primitiveCharacter p.val * (p.val : ℂ) ^ (-s))⁻¹

theorem factor_euler (χ : DirichletCharacter ℂ n) {s : ℂ} (hs : 1 < s.re) :
    HasProd (localTerm χ s) ((factor χ).value s) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  change HasProd (localTerm χ s) (χ.primitiveCharacter.LFunction s)
  rw [χ.primitiveCharacter.LFunction_eq_LSeries hs]
  exact χ.primitiveCharacter.LSeries_eulerProduct_hasProd hs

theorem local_identity (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (p : Nat.Primes) (s : ℂ) :
    (∏ χ : DirichletCharacter ℂ n, localTerm χ s p) = block K p s := by
  let m := n / p.val ^ n.factorization p.val
  let _ : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne n)).ne'⟩
  have ha : IsUnit (p.val : ZMod m) :=
    (ZMod.isUnit_prime_iff_not_dvd p.property).mpr (Nat.not_dvd_ordCompl p.property (NeZero.ne n))
  obtain ⟨hr, hg⟩ := splitting K n p
  unfold localTerm block
  rw [remove_p_part n p.val p.property, hr]
  exact unit_product ha hg _

def total (n : ℕ) [NeZero n] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ n, (factor χ).value s

/-- The two convergent Euler products have the same term at every prime. -/
theorem factorization (n : ℕ) [NeZero n] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    total n s = dedekindZeta K s := by
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have ht : HasProd (fun p => ∏ χ : DirichletCharacter ℂ n, localTerm χ s p) (total n s) :=
    hasProd_prod (s := Finset.univ) (f := fun χ : DirichletCharacter ℂ n => localTerm χ s)
      (a := fun χ => (factor χ).value s) (fun χ _ => factor_euler χ hs)
  have he : (fun p => ∏ χ : DirichletCharacter ℂ n, localTerm χ s p) =
      fun p => block K p s := funext fun p => local_identity n K p s
  rw [he] at ht
  exact ht.unique (grouped_euler K hs)

/-- The number field and the splitting field can supply different terms
for the rational algebra structure. Transport along its uniqueness. -/
local instance cyclotomicOverQ (n : ℕ) [NeZero n] [a : Algebra ℚ (CyclotomicField n ℚ)] :
    @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ a := by
  rw [Subsingleton.elim a (CyclotomicField.algebra n ℚ)]
  exact CyclotomicField.isCyclotomicExtension n ℚ

def continuation (n : ℕ) [NeZero n] : DedekindContinuation (CyclotomicField n ℚ) where
  value := total n
  holomorphic := by
    unfold total
    exact DifferentiableOn.fun_finsetProd (fun χ _ => regular (factor χ))
  euler_agreement := fun _ hs => factorization n (CyclotomicField n ℚ) hs

theorem abelian (n : ℕ) [NeZero n] : AbelianOverQ (CyclotomicField n ℚ) :=
  ⟨IsCyclotomicExtension.isGalois {n} ℚ _,
    isMulCommutative_iff.mp (IsCyclotomicExtension.isMulCommutative {n} ℚ _)⟩

/-- Number the characters once. No choice depends on s or on a strip zero. -/
def listing (n : ℕ) [NeZero n] :
    Fin (Fintype.card (DirichletCharacter ℂ n)) ≃ DirichletCharacter ℂ n :=
  (Fintype.equivFin _).symm

theorem listed_product (n : ℕ) [NeZero n] (s : ℂ) :
    (continuation n).value s = ∏ i, (factor (listing n i)).value s := by
  symm
  exact Fintype.prod_equiv (listing n) (fun i => (factor (listing n i)).value s)
    (fun χ => (factor χ).value s) (fun _ => rfl)

def containing (χ : DirichletCharacter ℂ n) (hχ : χ.IsPrimitive) :
    AbelianDirichletProduct χ (CyclotomicField n ℚ) where
  continuation := continuation n
  count := Fintype.card (DirichletCharacter ℂ n)
  factors := fun i => factor (listing n i)
  contains := by
    refine ⟨(listing n).symm χ, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact congrArg PrimitiveDirichletFactor.value (factor_of_primitive χ hχ)
  product_identity := fun s _ => listed_product n s

/-- The independent arithmetic record used by the abelian Dirichlet route. -/
theorem supply : CyclotomicFactorizationSupply := by
  intro q hq χ hχ
  exact ⟨CyclotomicField q ℚ, inferInstance, inferInstance, abelian q, ⟨containing χ hχ⟩⟩

end Secondgen.Admission.OddURH.WX03.Cyclotomic

end
