import MasterPackage.WeilThetaExactPolynomialNodesV66_uncompiled

set_option autoImplicit false

/-!
# Weil theta V66 isolated audit — UNCOMPILED

This audit follows the V61–V65 rational Gaussian ladder and forces the exact
finite-polynomial node packet, the generated rational-moment edge packet, and
the zero evaluation-radius conclusion.  The remaining sample-gap inequality is
an explicit premise and is not silently discharged here.

No theorem source is repaired in this audit.  No native work-pass, final
certification, database admission, binary publication, or A-Tier promotion is
claimed.
-/

#check MasterPackage.WeilThetaExactPolynomialNodesV66.exactPolynomialNodePacket
#check MasterPackage.WeilThetaExactPolynomialNodesV66.generatedExactThetaMomentEdgePacket
#check MasterPackage.WeilThetaExactPolynomialNodesV66.EXACT_POLYNOMIAL_NODES_HAVE_ZERO_EVALUATION_RADIUS

#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.exactPolynomialNodePacket
#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.generatedExactThetaMomentEdgePacket
#print axioms MasterPackage.WeilThetaExactPolynomialNodesV66.EXACT_POLYNOMIAL_NODES_HAVE_ZERO_EVALUATION_RADIUS
