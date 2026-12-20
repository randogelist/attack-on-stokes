import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Blocks
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03CyclotomicRecord

/-!
# WX-03. Record construction for blocks of arbitrary levels

The possible finite lists of labels are countable. A product zero
selects one vanishing label whose primitive character occurs in the
common cyclotomic product. No selected companion is needed here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH

theorem Label.zero_in_multiple (a : Label) {n : ℕ} [NeZero n] (hd : a.q ∣ n)
    {s : ℂ} (hs : InCriticalStrip s) (hz : a.value s = 0) : Cyclotomic.total n s = 0 := by
  let _ := a.nz
  have ho : WX01.OmitsFactors a.value a.core.value := by
    refine ⟨a.q.primeFactors, id, fun p => a.χ.primitiveCharacter p, ?_,
      fun s hs => a.decompose (strip_avoids_pole hs)⟩
    exact fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, a.χ.primitiveCharacter.norm_le_one p⟩
  obtain ⟨v, hv⟩ := ho.recover hs
  exact Cyclotomic.contains_zero hd a.χ (hv.trans (by rw [hz, mul_zero]))

namespace BlockModel

variable {H : StripLFamily} (M : BlockModel H)

include M in
theorem countable_strip : CountableStrip H := by
  let I := ↥(Set.range (restriction H))
  let rep : I → H.Object := fun i => i.property.choose
  let code : I → (Σ k : ℕ, Fin k → Label) := fun i => ⟨M.width (rep i), M.labels (rep i)⟩
  let eval := fun (c : Σ k : ℕ, Fin k → Label) (s : ℂ) => ∏ t, (c.2 t).value s
  have he (i : I) (z : {s : ℂ // InCriticalStrip s}) : i.val z = eval (code i) z.val :=
    (congrFun i.property.choose_spec z).symm.trans (M.value (rep i) z.property)
  have hi : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    funext z
    rw [he i z, he j z, h]
  exact hi.countable

include M in
theorem cyclotomic_zeros : CyclotomicZeros H := by
  intro L
  refine ⟨Descent.level (M.labels L), inferInstance, fun s hs hz => ?_⟩
  rw [M.value L hs] at hz
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
  exact (M.labels L j).zero_in_multiple (Descent.divides_level _ j) hs hj

def assignment : ZeroAssignment H :=
  Classical.choice (ZeroAssignment.exists_of_cover M.countable_strip M.cyclotomic_zeros)

def record : FiniteHeckeDedekindProduct literalDedekindFamily H := M.assignment.record

theorem record_outside (d : LiteralDedekindValue) (s : ℂ)
    (h : (¬ ∃ L, M.record.extension L = d) ∨ ¬ InCriticalStrip s) :
    M.record.dedekindValue d s = d.val s :=
  M.assignment.outside d s h

theorem record_count (L : H.Object) : M.record.count L = 1 := rfl

include M in
theorem record_cover : ZeroCover H.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover M.record

end BlockModel

end Secondgen.Admission.OddURH.WX03

end
