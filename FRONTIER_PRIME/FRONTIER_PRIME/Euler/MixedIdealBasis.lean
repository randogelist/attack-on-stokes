import FRONTIER_PRIME.Euler.ClassBasis

/-! Extend the integral basis of the class representative to a real basis
of the mixed space via its fractional ideal lattice. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K] (C : ClassGroup (𝓞 K))

abbrev classLattice : Submodule ℤ (mixedSpace K) :=
  idealLattice K (FractionalIdeal.mk0 K (inverseClassRep K C))

def idealIntMap : (inverseClassRep K C).val →ₗ[ℤ] classLattice K C :=
  let f := ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap
  (f.comp ((inverseClassRep K C).val.subtype.restrictScalars ℤ)).codRestrict
    (classLattice K C) (fun x =>
      (mem_idealLattice K _).mpr ⟨(x.val : K),
        (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨x.val, x.property, rfl⟩, rfl⟩)

theorem idealIntMap_apply (x : (inverseClassRep K C).val) :
    (idealIntMap K C x).val = mixedEmbedding K (x.val : K) := rfl

theorem idealIntMap_bijective : Function.Bijective (idealIntMap K C) := by
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    rw [idealIntMap_apply, idealIntMap_apply] at hh
    exact Subtype.ext (RingOfIntegers.coe_injective (mixedEmbedding_injective K hh))
  · intro v
    obtain ⟨y,hy,he⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K (inverseClassRep K C))).mp
      v.property
    change y ∈ ((inverseClassRep K C).val : FractionalIdeal (𝓞 K)⁰ K) at hy
    obtain ⟨a,ha,ha'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hy
    refine ⟨⟨a,ha⟩, Subtype.ext ?_⟩
    exact (congrArg (mixedEmbedding K) ha').trans he

def idealIntEquiv : (inverseClassRep K C).val ≃ₗ[ℤ] classLattice K C :=
  LinearEquiv.ofBijective (idealIntMap K C) (idealIntMap_bijective K C)

def idealRealBasis : Module.Basis (Coord K) ℝ (mixedSpace K) :=
  ((classBasis K C).map (idealIntEquiv K C)).ofZLatticeBasis ℝ (classLattice K C)

theorem idealRealBasis_span :
    Submodule.span ℤ (Set.range (idealRealBasis K C)) = classLattice K C :=
  ((classBasis K C).map (idealIntEquiv K C)).ofZLatticeBasis_span ℝ (classLattice K C)

def idealEmbedding : (Coord K → ℝ) ≃L[ℝ] mixedSpace K :=
  (idealRealBasis K C).equivFun.symm.toContinuousLinearEquiv

theorem idealEmbedding_integer (z : Coord K → ℤ) :
    idealEmbedding K C (fun i => (z i : ℝ)) =
      mixedEmbedding K (((classBasis K C).equivFun.symm z).val : K) := by
  let e := idealIntEquiv K C
  let b := (classBasis K C).map e
  let x := (classBasis K C).equivFun.symm z
  let B := b.ofZLatticeBasis ℝ (classLattice K C)
  change B.equivFun.symm (fun i => (z i : ℝ)) = (e x).val
  apply B.equivFun.injective
  rw [B.equivFun.apply_symm_apply, Module.Basis.equivFun_apply]
  funext i
  unfold B
  rw [Module.Basis.ofZLatticeBasis_repr_apply]
  change (z i : ℝ) = ((classBasis K C).repr (e.symm (e x)) i : ℝ)
  rw [e.symm_apply_apply]
  have h := (classBasis K C).equivFun.apply_symm_apply z
  rw [Module.Basis.equivFun_apply] at h
  exact congrArg (fun m : ℤ => (m : ℝ)) (congrFun h i).symm

theorem idealEmbedding_pointAt (n : NZ (Coord K)) :
    idealEmbedding K C (fun i => (n.val i : ℝ)) =
      mixedEmbedding K ((pointAt K C n).val : K) :=
  idealEmbedding_integer K C n.val

end
end FrontierPrime.Expanded.IdealOrbit
