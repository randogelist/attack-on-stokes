import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Edges
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Phase

/-! Conditional work target. The two outstanding estimates are explicit. -/
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut
set_option autoImplicit false

theorem cuts (hd : LargeDecay) (hw : EdgeCounts Difference.site) :
    Cuts (stopped Difference.site) :=
  cuts_of_edges (nc111_of_large hd) (edges_of_counts hw)

theorem nc113 (hd : LargeDecay) (hw : EdgeCounts Difference.site) :
    NC113 (stopped Difference.site) :=
  nc113_of_cuts (cuts hd hw)

theorem main (hd : LargeDecay) (hw : EdgeCounts Difference.site) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  Words.main (cuts hd hw)

#print axioms cuts
#print axioms nc113
#print axioms main
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut
