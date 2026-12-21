import FRONTIER_PRIME.Euler.ReciprocalNorm
import FRONTIER_PRIME.Euler.TraceInteger
import FRONTIER_PRIME.Euler.IntegralReflection

/-! A single generator gives both lattice inclusions. Swapping the ideals
reverses the pairing and uses the same class translation. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.mixedEmbedding NumberField.Units.dirichletUnitTheorem
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def integerPoint (C : ClassGroup (𝓞 K)) (z : Coord K → ℤ) : 𝓞 K :=
  ((classBasis K C).equivFun.symm z).val

theorem integerPoint_injective (C : ClassGroup (𝓞 K)) :
    Function.Injective (fun z => (integerPoint K C z : K)) := by
  intro z z' he
  exact (classBasis K C).equivFun.symm.injective
    (Subtype.ext (RingOfIntegers.coe_injective he))

theorem canonical_integer (C : ClassGroup (𝓞 K)) (y : logSpace K) (z : Coord K → ℤ) :
    canonicalFrame K C y (fun i => (z i : ℝ)) =
      flatten K (scaleMixed K (archChart K (0,y)) (classScale K (fieldDelta K) C)
        (mixedEmbedding K (integerPoint K C z : K))) := by
  rw [canonicalFrame, normalizedFrame, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, idealEmbedding_integer] <;> rfl

theorem canonical_basis (C : ClassGroup (𝓞 K)) (y : logSpace K) (i : Coord K) :
    canonicalFrame K C y (Pi.basisFun ℝ (Coord K) i) =
      flatten K (scaleMixed K (archChart K (0,y)) (classScale K (fieldDelta K) C)
        (mixedEmbedding K (integerPoint K C (Pi.basisFun ℤ (Coord K) i) : K))) := by
  rw [← canonical_integer]
  apply congrArg (canonicalFrame K C y)
  funext j
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem integral_image_of_generator (C D : ClassGroup (𝓞 K)) (y z : logSpace K)
    {a : 𝓞 K} (ha : a ≠ 0)
    (he : Ideal.span {a} = differentIdeal ℤ (𝓞 K) * (inverseClassRep K C).val *
      (inverseClassRep K D).val)
    (hN : ((Algebra.norm ℤ a).natAbs : ℝ) =
      classScale K (fieldDelta K) C * classScale K (fieldDelta K) D)
    (hu : archChart K (0,y) + archChart K (0,z) = -centeredVector K a) :
    IntegralImage (canonicalFrame K C y) (canonicalFrame K D z) := by
  let c := classScale K (fieldDelta K) C
  let u := archChart K (0,y)
  let w := fun m => reciprocalPoint K u c a (integerPoint K D m : K)
  refine ⟨w, (reciprocalPoint_injective K u c ha).comp (integerPoint_injective K D), ?_, ?_⟩
  · intro m
    rw [canonical_integer]
    exact reciprocalPoint_norm K ha (classScale_pos K _ C) (classScale_pos K _ D) hN hu _
  · intro m i
    let x := integerPoint K C (Pi.basisFun ℤ (Coord K) i)
    let b := integerPoint K D m
    have hx : x ∈ (inverseClassRep K C).val :=
      ((classBasis K C).equivFun.symm (Pi.basisFun ℤ (Coord K) i)).property
    have hb : b ∈ (inverseClassRep K D).val := ((classBasis K D).equivFun.symm m).property
    obtain ⟨n,hn⟩ := trace_integer K ha he hx hb
    refine ⟨n, ?_⟩
    rw [canonical_basis]
    refine (reciprocal_inner K u c (x : K) ((b : K) / (a : K))).trans ?_
    rw [← mul_div_assoc, hn, Rat.cast_intCast]

theorem integral_pairs : IntegralPairs K := by
  intro C y
  let a := dualElement K C
  let D := dualClass K C
  let z := dualShift K C - y
  have ha : a ≠ 0 := (Classical.choose_spec (dual_generator K C)).1
  have he : Ideal.span {a} = differentIdeal ℤ (𝓞 K) * (inverseClassRep K C).val *
      (inverseClassRep K D).val := (Classical.choose_spec (dual_generator K C)).2.1
  have hu : archChart K (0,y) + archChart K (0,z) = -centeredVector K a := by
    have hs : (0,y) + ((0,z) : ℝ × logSpace K) = (0,dualShift K C) := by
      refine Prod.ext (zero_add _) ?_
      change y + (dualShift K C - y) = dualShift K C
      abel
    rw [← map_add, hs]
    exact dualShift_spec K C
  refine ⟨integral_image_of_generator K C D y z ha he (dual_scale K C) hu,
    integral_image_of_generator K D C z y ha ?_ ?_ ?_⟩
  · rw [he, mul_right_comm]
  · rw [mul_comm (classScale K (fieldDelta K) D)]
    exact dual_scale K C
  · rw [add_comm]
    exact hu

end
end FrontierPrime.Expanded.IdealOrbit
