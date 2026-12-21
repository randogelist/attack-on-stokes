import FRONTIER_PRIME.Euler.GeneratorOrbit
import FRONTIER_PRIME.Euler.EpsteinSum

/-! A common coordinate index for all ideal representatives. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

abbrev Coord := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

theorem card_coord : Fintype.card (Coord K) = Module.finrank ℚ K :=
  (Module.finrank_eq_card_basis (integralBasis K)).symm

def classBasis (C : ClassGroup (𝓞 K)) :
    Module.Basis (Coord K) ℤ (inverseClassRep K C).val :=
  Ideal.selfBasis (RingOfIntegers.basis K) (inverseClassRep K C).val
    (mem_nonZeroDivisors_iff_ne_zero.mp (inverseClassRep K C).property)

def pointAt (C : ClassGroup (𝓞 K)) (n : NZ (Coord K)) : (inverseClassRep K C).val :=
  (classBasis K C).equivFun.symm n.val

theorem pointAt_nonzero (C : ClassGroup (𝓞 K)) (n : NZ (Coord K)) :
    (pointAt K C n : 𝓞 K) ≠ 0 := by
  intro he
  have hn : pointAt K C n = 0 := Subtype.ext he
  exact n.property ((classBasis K C).equivFun.symm.injective
    (hn.trans (map_zero (classBasis K C).equivFun.symm).symm))

def classPoint (p : ClassGroup (𝓞 K) × NZ (Coord K)) : Point K :=
  ⟨(p.1, (pointAt K p.1 p.2).val), pointAt_nonzero K p.1 p.2, (pointAt K p.1 p.2).property⟩

theorem classPoint_bijective : Function.Bijective (classPoint K) := by
  constructor
  · rintro ⟨C,m⟩ ⟨D,n⟩ h
    have hc : C = D := congrArg (fun q : Point K => q.val.1) h
    subst D
    have hn : pointAt K C m = pointAt K C n :=
      Subtype.ext (congrArg (fun q : Point K => q.val.2) h)
    have hm : m = n := Subtype.ext ((classBasis K C).equivFun.symm.injective hn)
    rw [hm]
  · rintro ⟨⟨C,a⟩,ha,hC⟩
    let x : (inverseClassRep K C).val := ⟨a,hC⟩
    have hx : x ≠ 0 := fun h => ha (congrArg Subtype.val h)
    let n : NZ (Coord K) := ⟨(classBasis K C).equivFun x,
      fun h => hx ((classBasis K C).equivFun.injective
        (h.trans (map_zero (classBasis K C).equivFun).symm))⟩
    have hn : pointAt K C n = x := (classBasis K C).equivFun.symm_apply_apply x
    exact ⟨(C,n), Subtype.ext (Prod.ext rfl (congrArg Subtype.val hn))⟩

def classPointEquiv : ClassGroup (𝓞 K) × NZ (Coord K) ≃ Point K :=
  Equiv.ofBijective (classPoint K) (classPoint_bijective K)

theorem classPointEquiv_apply (C : ClassGroup (𝓞 K)) (n : NZ (Coord K)) :
    (classPointEquiv K (C,n)).val = (C,(pointAt K C n).val) := rfl

end
end FrontierPrime.Expanded.IdealOrbit
