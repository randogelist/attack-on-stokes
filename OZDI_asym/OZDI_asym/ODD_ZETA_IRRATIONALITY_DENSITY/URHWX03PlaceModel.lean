import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SplitModel

/-!
# WX-03. Constructing the model over varying base fields

The prime contribution is a sum over norm-p places. A finite set of
exceptional places maps to a finite set of rational norms. Setting a
parameter to zero, including at a deleted place, changes the actual row.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open NumberField TheEndOfRH WX02 WX01.PlaceLog Descent
open scoped Classical

structure PlacePresentation (K : Type) [Field K] [NumberField K] where
  value : ℂ → ℂ
  regular : DifferentiableOn ℂ value ({1}ᶜ : Set ℂ)
  parameter : Place K → ℂ
  bound : ∀ v, ‖parameter v‖ ≤ 1
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => (1 - parameter v * idealTerm s v.asIdeal)⁻¹) (value s)

namespace PlacePresentation

variable {K : Type} [Field K] [NumberField K] (A : PlacePresentation K)

def row : EulerRow where
  value := A.value
  regular := A.regular
  coeff := coeff A.parameter
  support _ := coeff_vanish _
  expansion := ⟨coeff_vanish _ not_isPrimePow_one, fun s hs =>
    ⟨summable A.bound hs, (A.euler s hs).unique (hasProd A.bound hs)⟩⟩

def TrivialAtSplit (B : Type) [Field B] [NumberField B] : Prop :=
  ∃ E : Finset (Place K), ∀ p : Nat.Primes, Split B p →
    ∀ v ∈ atNorm K p.val, v ∉ E → A.parameter v = 1

variable {B : Type} [Field B] [NumberField B] [IsGalois ℚ B]

theorem first_at_split (e : K →ₐ[ℚ] B) (h : A.TrivialAtSplit B) :
    ∃ S : Finset Nat.Primes, ∀ p ∉ S, Split B p →
      A.row.coeff p.val = (Module.finrank ℚ K : ℂ) := by
  obtain ⟨E, hE⟩ := h
  let S := (E.image fun v => Ideal.absNorm v.asIdeal).subtype Nat.Prime
  refine ⟨S, fun p hp hb => ?_⟩
  have he : A.row.coeff p.val = fieldRow K p.val := by
    change coeff A.parameter p.val = _
    rw [fieldRow, coeff_prime _ p.property, coeff_prime _ p.property]
    unfold traceOne
    apply Finset.sum_congr rfl
    intro v hv
    exact hE p hb v hv fun hmem => hp
      (Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨v, hmem, mem_atNorm.mp hv⟩))
  exact he.trans ((row_split K p).mpr (split_of_embedding e p hb))

variable {H : StripLFamily} (base : H.Object → Type)
    [∀ L, Field (base L)] [∀ L, NumberField (base L)]
    (P : ∀ L, PlacePresentation (base L))
    (matchesAt : ∀ L, StripMatch (H.value L) (P L).value)

def model : EulerModel H where
  row L := (P L).row
  identify := matchesAt
  width L := Module.finrank ℚ (base L)
  positive _ := Module.finrank_pos

theorem over (e : ∀ L, base L →ₐ[ℚ] B) (h : ∀ L, (P L).TrivialAtSplit B) :
    (model (H := H) base P matchesAt).Over B :=
  fun L => (P L).first_at_split (e L) (h L)

end PlacePresentation

end Secondgen.Admission.OddURH.WX03

end
