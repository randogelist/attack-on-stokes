import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Powers
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Conductor

/-!
# WX-03. Recognition of a prescribed subgroup product

The test allows arbitrary input moduli, order and multiplicity. On
success the actual slots are in bijection with the subgroup, with no
genuine Euler deletion in any slot.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH DirichletCharacter
open scoped Classical

variable {n k : ℕ} [NeZero n] (X : Subgroup (DirichletCharacter ℂ n))

namespace Abelian

def canonical (j : Fin (Fintype.card X)) : Label :=
  Label.ofPrimitive (Cyclotomic.factor (listing X j).val)

theorem canonical_injective : Function.Injective (fun j => (canonical X j).core) := by
  intro i j he
  simp only [canonical, Label.core_ofPrimitive] at he
  exact (listing X).injective (Subtype.ext (Cyclotomic.factor_injective n he))

variable (A : Fin k → Label)

def Passes : Prop :=
  (∃ e : X ≃ Fin k, ∀ ψ, (A (e ψ)).core = Cyclotomic.factor ψ.val) ∧ ∀ i, (A i).Full

private theorem reindex (e : X ≃ Fin k)
    (he : ∀ ψ, (A (e ψ)).core = Cyclotomic.factor ψ.val) (s : ℂ) :
    (∏ i, (A i).core.value s) = total X s := by
  symm
  exact Fintype.prod_equiv e (fun ψ => (Cyclotomic.factor ψ.val).value s)
    (fun i => (A i).core.value s)
    (fun ψ => congrArg (fun D : PrimitiveDirichletFactor => D.value s) (he ψ).symm)

theorem product_iff :
    (∀ s, InCriticalStrip s → (∏ i, (A i).value s) = total X s) ↔ Passes X A := by
  constructor
  · intro h
    have hh : Lists.Same A (canonical X) :=
      fun s hs => (h s hs).trans (listed_product X s)
    obtain ⟨e, he⟩ := Lists.permutation A (canonical X) hh (canonical_injective X)
    simp only [canonical, Label.core_ofPrimitive] at he
    let b := (listing X).symm.trans e
    have hb (ψ : X) : (A (b ψ)).core = Cyclotomic.factor ψ.val := by
      change (A (e ((listing X).symm ψ))).core = _
      rw [he, Equiv.apply_symm_apply]
    exact ⟨⟨b, hb⟩, Lists.full A fun s hs => (h s hs).trans (reindex X A b hb s).symm⟩
  · rintro ⟨⟨e, he⟩, hf⟩ s hs
    refine Eq.trans ?_ (reindex X A e he s)
    exact Finset.prod_congr rfl fun i _ => (A i).value_of_full (hf i) (strip_avoids_pole hs)

end Abelian

namespace DirichletModel

variable {H : StripLFamily} (M : DirichletModel H) (L : H.Object)

theorem test_subgroup (f : Fin k → H.Object) :
    (∀ s, InCriticalStrip s → (∏ i, H.value (f i) s) = Abelian.total X s) ↔
      Abelian.Passes X (fun i => M.label (f i)) := by
  rw [← Abelian.product_iff]
  have hh (s : ℂ) (hs : InCriticalStrip s) :
      (∏ i, H.value (f i) s) = ∏ i, (M.label (f i)).value s :=
    Finset.prod_congr rfl fun i _ => M.value (f i) hs
  exact ⟨fun h s hs => (hh s hs).symm.trans (h s hs), fun h s hs => (hh s hs).trans (h s hs)⟩

def PowerReady : Prop :=
  (M.label L).Full ∧ ∀ ψ ∈ Subgroup.zpowers (M.label L).core.character,
    ∃ A : H.Object, (M.label A).Full ∧
      (M.label A).core = @Cyclotomic.factor _ (M.label L).core.nonzero ψ

/-- Every target subgroup contains the lift of the designated primitive
character. Its order therefore divides the length of the proposed list. -/
theorem forced (h : SubgroupList H L X k) :
    (M.label L).core.modulus ∣ n ∧ orderOf (M.label L).core.character ∣ k ∧ M.PowerReady L := by
  obtain ⟨f, ⟨i, hi⟩, he⟩ := h
  obtain ⟨⟨e, heq⟩, hf⟩ := (M.test_subgroup X f).mp he
  obtain ⟨x, hx⟩ := e.surjective i
  have hc : (M.label L).core = Cyclotomic.factor x.val := by
    rw [← hi, ← hx]
    exact heq x
  have hd : (M.label L).core.modulus ∣ n := by
    rw [hc]
    exact x.val.conductor_dvd_level
  let _ : NeZero (M.label L).core.modulus := (M.label L).core.nonzero
  have hm : changeLevel hd (M.label L).core.character ∈ X := by
    have hx' : changeLevel hd (M.label L).core.character = x.val := by
      apply Cyclotomic.factor_injective n
      change Cyclotomic.factor (changeLevel hd (M.label L).core.character) =
        Cyclotomic.factor x.val
      rw [Cyclotomic.factor_raise, Cyclotomic.factor_self]
      exact hc
    rw [hx']
    exact x.property
  refine ⟨hd, ?_, ?_, ?_⟩
  · have ho := X.orderOf_dvd_natCard hm
    rw [orderOf_injective _ (changeLevel_injective (R := ℂ) hd), Nat.card_congr e, Nat.card_fin] at ho
    exact ho
  · rw [← hi]
    exact hf i
  · intro ψ hψ
    have hl : Subgroup.zpowers (M.label L).core.character ≤
        X.comap (changeLevel (R := ℂ) hd) := Subgroup.zpowers_le.mpr hm
    let y : X := ⟨changeLevel hd ψ, hl hψ⟩
    exact ⟨f (e y), hf _, (heq y).trans (Cyclotomic.factor_raise hd ψ)⟩

end DirichletModel

end Secondgen.Admission.OddURH.WX03

end
