import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Transport
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SubfieldTest

/-!
# WX-03. Every literal target of a Dirichlet list

The original target can be any number field. Equality on the strip
recovers the degree and embeds that field into the cyclotomic field
at any common level. Transport the very same continuation to the image
field before applying the subgroup product.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField TheEndOfRH Set
open scoped Classical

variable {k : ℕ} (A : Fin k → Label)

def Matches (v : ℂ → ℂ) : Prop :=
  ∀ s, InCriticalStrip s → (∏ i, (A i).value s) = v s

def level := ∏ i, (A i).q

instance level_neZero : NeZero (level A) :=
  ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (A i).nz.out⟩

theorem divides_level (i : Fin k) : (A i).q ∣ level A :=
  Finset.dvd_prod_of_mem (fun j => (A j).q) (Finset.mem_univ i)

variable {K : Type} [Field K] [NumberField K]

theorem on_right (D : DedekindContinuation K) (h : Matches A D.value) : OnRight K A := by
  let V := fun s => ∏ i, (A i).value s
  have hr : DifferentiableOn ℂ V ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.fun_finsetProd fun i _ => (A i).regular
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  obtain ⟨z, hz, he⟩ := match_of_strip (a := V) (b := D.value) h
  have hall : Set.EqOn V D.value ({1}ᶜ : Set ℂ) :=
    (hr.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_frequently_eq
      (D.holomorphic.analyticOnNhd isOpen_compl_singleton) hc (strip_avoids_pole hz) he
  intro s hs
  have hn : s ≠ 1 := by intro e; rw [e, Complex.one_re] at hs; exact lt_irrefl _ hs
  exact (hall hn).trans (D.euler_agreement s hs)

variable {n : ℕ} [NeZero n]

attribute [local instance] Cyclotomic.cyclotomicOverQ

theorem field_of_list (ha : ∀ i, (A i).q ∣ n) (D : DedekindContinuation K)
    (h : Matches A D.value) : k = Module.finrank ℚ K ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ) :=
  embed A ha (on_right A D h) (CyclotomicField n ℚ)

def onImage {B : Type} [Field B] [NumberField B] (D : DedekindContinuation K)
    (f : K →ₐ[ℚ] B) : DedekindContinuation f.fieldRange where
  value := D.value
  holomorphic := D.holomorphic
  euler_agreement s hs := (D.euler_agreement s hs).trans
    (congrFun (zeta_congr f.equivFieldRange) s)

theorem image_product (D : DedekindContinuation K) (f : K →ₐ[ℚ] CyclotomicField n ℚ)
    {s : ℂ} (hs : InCriticalStrip s) :
    D.value s = Abelian.total (Abelian.dual n (CyclotomicField n ℚ) f.fieldRange.fixingSubgroup) s := by
  let _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  exact Abelian.any_continuation n (CyclotomicField n ℚ) f.fieldRange (onImage D f) hs

/-- The literal reading is identified at every strip point, independently
of the choice of its number field representative. -/
theorem capture (ha : ∀ i, (A i).q ∣ n) (d : LiteralDedekindValue) (h : Matches A d.val) :
    ∃ X : Subgroup (DirichletCharacter ℂ n),
      ∀ s, InCriticalStrip s → d.val s = Abelian.total X s := by
  obtain ⟨K, fK, nfK, D, he⟩ := d.property
  let _ : Field K := fK
  let _ : NumberField K := nfK
  have hm : Matches A D.value := fun s hs => (h s hs).trans (congrFun he s).symm
  obtain ⟨f⟩ := (field_of_list A ha D hm).2
  exact ⟨Abelian.dual n (CyclotomicField n ℚ) f.fieldRange.fixingSubgroup,
    fun s hs => (congrFun he s).symm.trans (image_product D f hs)⟩

theorem exists_iff_subgroup (ha : ∀ i, (A i).q ∣ n) :
    (∃ d : LiteralDedekindValue, Matches A d.val) ↔
      ∃ X : Subgroup (DirichletCharacter ℂ n), Abelian.Passes X A := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨X, hx⟩ := capture A ha d h
    exact ⟨X, (Abelian.product_iff X A).mp fun s hs => (h s hs).trans (hx s hs)⟩
  · rintro ⟨X, hx⟩
    exact ⟨Abelian.literal X, (Abelian.product_iff X A).mpr hx⟩

end Secondgen.Admission.OddURH.WX03.Descent

end
