# From ordinary RH to ordinary twin primes under the mixed sieve comparison

The target is `+ForwardTPC.main:leanArts`. This package joins `RHRed` and `AttackOnTPC` without changing either dependency. The input `CX_RH_TPC_MIXED_SIEVE` is imported unchanged from [Definitions](../attack-on-tpc/AttackOnTPC/RHTPC/Spine/Definitions.lean).

The rank argument proves that a one-sided upper estimate for the first Riesz sum suffices for $B(X)=o(X^4)$. Applying the mixed comparison then gives $R(X)\le X+o(X)$. The signed Abel test produces unbounded cutoffs with positive surplus, which forces unbounded twin mass.

The source separates two ways to obtain the progression estimate.

* `tpc_of_rh_and_bv` takes the fixed-residue consequence of classical Bombieri–Vinogradov explicitly.
* `tpc_of_ordinary_rh` uses the project's nonprincipal zero theorem together with ordinary RH, the uniform finite explicit formula and character orthogonality. The native source prints the axioms of these dependencies and of the final result.

The mixed comparison remains conjectural. Source preparation alone gives no proof status. Use a matching worker result and the axiom reports for the exact revision.

[The paper proof](Quantitative.md) uses classical Bombieri–Vinogradov to obtain a stronger lower bound at all large cutoffs under the same two assumptions. Its numerical constant is separate from the cofinal Lean result.
