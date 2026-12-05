# GRAND_RH weighted arithmetic Fourier closure

Branch: langlands-angle. Continuation of GrandRHAxiomTransport; original
GrandRHArithmeticSkeletonAudit target and dependency pins are unchanged.

For c_k=T_pi,k and b>1 set a_k=c_k/b^k and S_b=sum_{k>=0}|a_k|.
A strictly smaller base q in (1,b) gives summability by geometric
comparison from subexponential growth. Conversely each term is bounded
by the full nonnegative sum. The two conditions are exactly equivalent.

On finite supports the upper-triangle row and column sums of
w(j-i)=|a_(j-i)| are each bounded by S_b: the respective gap maps are
injective on the strict upper-triangle support. The inequality
2 |x_i| |x_j| <= |x_i|^2+|x_j|^2 then yields
|offDiagonalForm| <= 2 S_b vectorEnergy.
Thus the full Toeplitz converse, not just two-coordinate positivity, is
derived. Together with the previous pair lemma and V(N)=1 this identifies
HVRTransfer iff PositiveToeplitz iff WeightedL1 iff Subexponential.
The HVR normalization alone still cannot supply any of these conditions.

The explicit Fourier density is
 W_b(z)=1+2 S_b+2 Re sum_{k>=1} a_k conj(z)^k, |z|=1.
It satisfies 1<=W_b<=1+4 S_b, and the series is uniformly absolutely
convergent on the circle on paper. Given an actual normalized circle
Fourier base and the measurable-density / termwise-integration exchange,
the code constructs measure.withDensity(ofReal W_b), proves finiteness,
support on the circle, and derives its positive-power moments by
orthogonality. Herglotz existence is not an axiom in this construction.
The base Haar realization, density measurability and series exchange are
still explicit standard analytical provider interfaces; no claim that
these are all formalized natively. No multiplication-operator or
resolvent identity is asserted in this revision.

The completed-zero equivalence uses ExponentialTail, TaylorObstruction,
NoRightZeroTaylorControl and CompletedRightExactness. The latter is the
explicit reverse right-half zero readout, not an assumed RH statement.
The forward all-automorphic receiving root needs the prior exact completed
coverage, tail, obstruction and weighted L1 estimate only (besides the
completed normalization data). The universal weighted L1 estimate
remains open; it is equivalent to completed RH subject to the specified
analytic conditions. No new custom axioms, target axiom, sorry or
unconditional proof claim. All evidence is source preparation until
the matching native build and audit pass.

Native target: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
Worker: leaner-e-01. Toolchain and Mathlib foundation unchanged.
