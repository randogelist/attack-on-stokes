import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.AssembleCut

/-! Conditional work target. The two outstanding estimates are explicit. -/
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut
set_option autoImplicit false

theorem cuts (hd : NC111) (hw : WindowEstimate Difference.site) :
    Cuts (stopped Difference.site) :=
  cuts_of_estimates hd hw

theorem nc113 (hd : NC111) (hw : WindowEstimate Difference.site) :
    NC113 (stopped Difference.site) :=
  nc113_of_cuts (cuts hd hw)

theorem main (hd : NC111) (hw : WindowEstimate Difference.site) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  Words.main (cuts hd hw)

#print axioms cuts
#print axioms nc113
#print axioms main
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut
