import TheEndOfRH.LiteratureRH.Descent.ArtinDirichletProduct
import TheEndOfRH.LiteratureRH.Descent.ProviderRH05

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts
open CanonicalProviders ProviderRH08Dirichlet
open ArtinDirichletProduct (net regroup)

structure Factors (K : Type) [Field K] [NumberField K] where
  count : ℕ
  D : Fin count → Label
  a : Fin count → ℤ
  key : Fin count → Fin count
  same : ∀ i (s : ℂ), 1 < s.re → value (D i) s = value (D (key i)) s
  pos : ∀ j, 0 ≤ net a key j
  agreement : ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta K s = ∏ i, value (D i) s ^ (a i)

variable {K : Type} [Field K] [NumberField K]

def continuation (P : Factors K) : DedekindContinuation K where
  value := fun s => ∏ j, value (P.D j) s ^ (net P.a P.key j).toNat
  holomorphic := by
    refine DifferentiableOn.fun_finsetProd (fun j _ => ?_)
    letI := (P.D j).positive
    intro s hs
    have hd : DifferentiableAt ℂ (value (P.D j)) s :=
      DirichletCharacter.differentiableAt_LFunction (P.D j).χ s (.inl (show s ≠ 1 from hs))
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  euler_agreement := by
    intro s hs
    rw [P.agreement s hs]
    apply regroup P.a P.key (fun i => value (P.D i) s) _ (fun i => P.same i s hs) P.pos
    intro i
    letI := (P.D i).positive
    have hn : s ≠ 1 := by intro he; rw [he, Complex.one_re] at hs; exact lt_irrefl _ hs
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (P.D i).χ (.inr hn) hs.le

theorem support (P : Factors K) (f : DedekindContinuation K) (s : ℂ)
    (hs : InCriticalStrip s) (hz : f.value s = 0) :
    ∃ j, 0 < net P.a P.key j ∧ value (P.D j) s = 0 := by
  rw [f.eq_of_strip (continuation P) hs] at hz
  change (∏ j, value (P.D j) s ^ (net P.a P.key j).toNat) = 0 at hz
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨j, ?_, ?_⟩
  · by_contra! h
    rw [Int.toNat_of_nonpos h, pow_zero] at hj
    exact one_ne_zero hj
  · by_contra hn
    exact pow_ne_zero _ hn hj

theorem descent (P : Factors K) (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    DedekindFieldRH K :=
  (ProviderRH03.field_iff F hu).2 ⟨continuation P⟩

#print axioms continuation
#print axioms support
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts
