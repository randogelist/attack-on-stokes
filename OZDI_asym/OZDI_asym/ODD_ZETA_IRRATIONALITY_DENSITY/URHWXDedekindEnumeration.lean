import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindBoxes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHField
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# WX-02. Enumerating all represented continuations away from one

Give each presented field a rational polynomial using a power basis.
Two presentations with the same polynomial have equivalent rings of
integers and equal Dirichlet coefficients. This gives one sequence of
representatives on the punctured plane. The value assigned at the pole
is deliberately excluded from the countability statement.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Prefix

open NumberField TheEndOfRH
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Mapping an ideal along an equivalence also transports its quotient. -/
theorem norm_map (e : 𝓞 K ≃+* 𝓞 L) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (e : 𝓞 K →+* 𝓞 L)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr
    (Ideal.quotientEquiv I (I.map (e : 𝓞 K →+* 𝓞 L)) e rfl).symm.toEquiv

theorem counts_eq (e : K ≃ₐ[ℚ] L) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // Ideal.absNorm J = n} := by
  let u : 𝓞 K ≃+* 𝓞 L := e.toRingEquiv.toIntAlgEquiv.mapIntegralClosure.toRingEquiv
  let v : Ideal (𝓞 K) ≃ Ideal (𝓞 L) :=
    (Ideal.relIsoOfBijective (u : 𝓞 K →+* 𝓞 L) u.bijective).symm.toEquiv
  refine Nat.card_congr (Equiv.subtypeEquiv v ?_)
  intro I
  change Ideal.absNorm I = n ↔ Ideal.absNorm (I.map (u : 𝓞 K →+* 𝓞 L)) = n
  rw [norm_map]

/-- Equality of the defining series. No continuation is evaluated by
summing a series inside the strip. -/
theorem series_eq (e : K ≃ₐ[ℚ] L) (s : ℂ) :
    dedekindZeta K s = dedekindZeta L s := by
  unfold dedekindZeta
  refine LSeries_congr ?_ s
  intro n _
  exact congrArg (fun j : ℕ => (j : ℂ)) (counts_eq e n)

theorem continuation_eq (e : K ≃ₐ[ℚ] L) (D : DedekindContinuation K)
    (E : DedekindContinuation L) : Set.EqOn D.value E.value ({1}ᶜ : Set ℂ) := by
  let E' : DedekindContinuation K := {
    value := E.value
    holomorphic := E.holomorphic
    euler_agreement := fun s hs => (E.euler_agreement s hs).trans (series_eq e s).symm }
  exact D.eqOn_punctured E'

def code (K : Type) [Field K] [NumberField K] : Polynomial ℚ :=
  minpoly ℚ (Field.powerBasisOfFiniteOfSeparable ℚ K).gen

def Presents (p : Polynomial ℚ) (d : LiteralDedekindValue) : Prop :=
  ∃ (K : Type) (f : Field K) (nf : @NumberField K f)
    (D : @DedekindContinuation K f nf), @code K f nf = p ∧ D.value = d.val

theorem has_code (d : LiteralDedekindValue) : ∃ p, Presents p d := by
  obtain ⟨K, f, nf, D, he⟩ := d.property
  exact ⟨@code K f nf, K, f, nf, D, rfl, he⟩

theorem Presents.agree {p : Polynomial ℚ} {d d' : LiteralDedekindValue}
    (hd : Presents p d) (hd' : Presents p d') : Set.EqOn d.val d'.val ({1}ᶜ : Set ℂ) := by
  obtain ⟨K, f, nf, D, hc, hD⟩ := hd
  obtain ⟨L, g, ng, E, hc', hE⟩ := hd'
  let _ : Field K := f
  let _ : NumberField K := nf
  let _ : Field L := g
  let _ : NumberField L := ng
  rw [← hD, ← hE]
  let e : K ≃ₐ[ℚ] L := (Field.powerBasisOfFiniteOfSeparable ℚ K).equivOfMinpoly
    (Field.powerBasisOfFiniteOfSeparable ℚ L) (hc.trans hc'.symm)
  exact continuation_eq e D E

/-- Only use codes that already come with a represented continuation. -/
abbrev Key := {p : Polynomial ℚ // ∃ d : LiteralDedekindValue, Presents p d}

private theorem keys_countable : Countable Key := by
  let _ : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  unfold Key
  infer_instance

private theorem keys_nonempty : Nonempty Key := by
  let D : DedekindContinuation ℚ := {
    value := riemannZeta
    holomorphic := fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    euler_agreement := fun _ hs => (dedekind_degree_one (K := ℚ) (by simp) hs).symm }
  obtain ⟨p, hp⟩ := has_code D.toLiteralValue
  exact ⟨⟨p, D.toLiteralValue, hp⟩⟩

theorem exists_enumeration :
    ∃ b : ℕ → LiteralDedekindValue, ∀ d : LiteralDedekindValue,
      ∃ j, Set.EqOn (b j).val d.val ({1}ᶜ : Set ℂ) := by
  let _ : Countable Key := keys_countable
  let _ : Nonempty Key := keys_nonempty
  obtain ⟨f, hf⟩ := exists_surjective_nat Key
  refine ⟨fun j => (f j).property.choose, fun d => ?_⟩
  obtain ⟨p, hp⟩ := has_code d
  let k : Key := ⟨p, d, hp⟩
  obtain ⟨j, hj⟩ := hf k
  refine ⟨j, ?_⟩
  change Set.EqOn (f j).property.choose.val d.val ({1}ᶜ : Set ℂ)
  rw [hj]
  exact Presents.agree k.property.choose_spec hp

/-- Fixed once for all target families and all boxes. -/
def entry (j : ℕ) : LiteralDedekindValue := exists_enumeration.choose j

theorem entry_spec (d : LiteralDedekindValue) :
    ∃ j, Set.EqOn (entry j).val d.val ({1}ᶜ : Set ℂ) :=
  exists_enumeration.choose_spec d

#print axioms counts_eq
#print axioms continuation_eq
#print axioms Presents.agree
#print axioms entry_spec

end Secondgen.Admission.OddURH.WX02.Prefix

end
