import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03NormalCore
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# WX-03. Transport and the ambient Galois field

A rational field isomorphism preserves all integral ideal counts.
Embed two number fields into the compositum of their normal closures
inside one algebraic closure, then apply the first-trace argument.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem preserves_norm (e : 𝓞 K ≃+* 𝓞 L) (I : Ideal (𝓞 K)) :
    Ideal.absNorm I = Ideal.absNorm (e.idealComapOrderIso.symm I) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (e.idealComapOrderIso.symm I) e rfl).toEquiv

def idealEquiv (e : K ≃ₐ[ℚ] L) (m : ℕ) :
    {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ≃ {J : Ideal (𝓞 L) // Ideal.absNorm J = m} := by
  let r : 𝓞 K ≃+* 𝓞 L := (RingOfIntegers.mapAlgEquiv (k := ℚ) e).toRingEquiv
  refine Equiv.subtypeEquiv r.idealComapOrderIso.symm.toEquiv fun I => ?_
  change Ideal.absNorm I = m ↔ Ideal.absNorm (r.idealComapOrderIso.symm I) = m
  rw [preserves_norm r I]

/-- This equality concerns the ideal-counting series. It imposes no
choice for the value of a continuation at its pole. -/
theorem zeta_congr (e : K ≃ₐ[ℚ] L) : dedekindZeta K = dedekindZeta L := by
  have he : (fun m : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) =
      fun m : ℕ => (Nat.card {I : Ideal (𝓞 L) // Ideal.absNorm I = m} : ℂ) := by
    funext m
    rw [Nat.card_congr (idealEquiv e m)]
  funext s
  rw [dedekindZeta, dedekindZeta, he]

set_option backward.isDefEq.respectTransparency false in
private theorem in_common_field (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {P : Prop} (step : ∀ (T : Type) [Field T] [NumberField T] [IsGalois ℚ T],
      (K →ₐ[ℚ] T) → (L →ₐ[ℚ] T) → P) : P := by
  let Ω := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let g : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let T : IntermediateField ℚ Ω := normalClosure ℚ K Ω ⊔ normalClosure ℚ L Ω
  let _ : NumberField T := NumberField.of_module_finite ℚ T
  let _ : IsGalois ℚ T := ⟨inferInstance, inferInstance⟩
  have hf : f.fieldRange ≤ T := f.fieldRange_le_normalClosure.trans le_sup_left
  have hg : g.fieldRange ≤ T := g.fieldRange_le_normalClosure.trans le_sup_right
  exact step T ((IntermediateField.inclusion hf).comp f.equivFieldRange.toAlgHom)
    ((IntermediateField.inclusion hg).comp g.equivFieldRange.toAlgHom)

variable {k n : ℕ} [NeZero n] (A : Fin k → Label)

set_option backward.isDefEq.respectTransparency false in
theorem embed (ha : ∀ i, (A i).q ∣ n) (h : OnRight K A)
    (B : Type) [Field B] [NumberField B] [IsCyclotomicExtension {n} ℚ B] :
    k = Module.finrank ℚ K ∧ Nonempty (K →ₐ[ℚ] B) := by
  apply in_common_field K B
  intro T fT nfT galT f g
  let _ : IsCyclotomicExtension {n} ℚ g.fieldRange :=
    IsCyclotomicExtension.equiv {n} ℚ B g.equivFieldRange
  have hF : OnRight f.fieldRange A := fun s hs =>
    (h s hs).trans (congrFun (zeta_congr f.equivFieldRange) s)
  obtain ⟨hk, hle⟩ := of_euler T f.fieldRange g.fieldRange A ha hF
  refine ⟨hk.trans f.equivFieldRange.toLinearEquiv.finrank_eq.symm, ⟨?_⟩⟩
  exact g.equivFieldRange.symm.toAlgHom.comp
    ((IntermediateField.inclusion hle).comp f.equivFieldRange.toAlgHom)

end Secondgen.Admission.OddURH.WX03.Descent

end
