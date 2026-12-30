import CollatzReciprocal20.Spine.FromPrimitive

/-! Focused work check. The one-step primitive estimate is still an input. -/
namespace CollatzRS20

theorem histogram_of_primitive (h : PrimitiveBound 100014) : HistogramBound :=
  histogram_of_bxm28 (bxm28_of_primitive 100011 h)

theorem histogram_of_reduced (h : ReducedStep 100014) : HistogramBound :=
  histogram_of_bxm28 (bxm28_of_reduced 100011 h)

#print axioms offsetVariation_eq
#print axioms prefixFiber_joint
#print axioms bxm28_of_primitive
#print axioms histogram_of_reduced

end CollatzRS20
