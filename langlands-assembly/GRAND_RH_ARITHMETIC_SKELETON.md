# GRAND_RH: top-level arithmetic L² skeleton

Branch: langlands-angle. New research lane, distinct from the existing
abstract GRAND_RH_PLUS and UNIVERSAL_RH_PLUS selected-family assemblies.
The repository-level MMSM project goal and the existing pin are unchanged.

## Intended statement

For every number field K, integer n >= 1, and unitary cuspidal automorphic
representation pi of GL_n(A_K), every zero rho of the standard L(s,pi)
with 0 < Re(rho) < 1 has Re(rho) = 1/2.

The Lean target GRAND_RH_on is parametrized by AutomorphicUniverse. The
concrete automorphic category, standard L-functions and exact coverage are
external construction obligations. The structure must not be instantiated
with a smaller selected family and advertised as all automorphic L-functions.

## Minimal conditional spine

  all-number-field automorphic coefficients and contragredient
    -> actual regularized L(s,pi) / Cayley logarithmic derivative
    -> exact Taylor coefficients c_pi,k
    -> finite prime–Laguerre coefficients T_pi,k
    -> exponentially decaying truncation remainder
    -> finite arithmetic subexponential bound
    -> Taylor subexponential bound (derived)
    -> exclusion of right-of-line zeros (derived from local obstruction)
    -> reflection across the critical line (derived using the functional equation input)
    -> GRAND_RH
    -> GRAND_RH_on for the exact covered universe.

Definitions use s(w)=3+5w/(1-w), L_k^(1)(x) by its finite polynomial formula,
and T_pi,k=r_pi,k-5 sum_{2<=n<=floor(exp(4k))} Lambda_pi(n)n^(-3)L_k^(1)(5 log n).
The optional PrimeLaguerreIdentity records the infinite-sum identity. The
stronger tail interface controls |c-T| by B_pi (677/1000)^k; the receiving
theorem uses only its boundedness consequence.

The genuine missing arithmetic estimate is, for every datum and b>1,
there exists C>=0 such that |T_pi,k| <= C b^k for every k.
TaylorObstruction is a local analytic bridge: an actual off-line right zero
creates a logarithmic-derivative pole in the disk, hence a Taylor radius <1.
A full proof must verify the holomorphic germ, exact pole factor and local
noncancellation, not assume a target-level RH theorem. The no-right-zero
converse is required only by the optional equivalence theorem.

## Optional arithmetic L² / Hardy / Gram atlas

Explicit formulas are provided for Riesz-smoothed inverse-coefficient energy,
the causal arithmetic kernel, disk polynomial approximation error, Toeplitz
Gram determinants and their ratios, and the Szegő–Jensen defect. The
L2AtlasConditions fields are pointwise analytical obligations, not proved
identities of this skeleton. In particular the concrete coefficient provider
must establish its Dirichlet series, inverse convolution, logarithmic
derivative, meromorphic continuation and pole-cancellation identities.
The causal kernel interface is likewise explicit, not an inhabited provider.
Lean totalizes integrals/divisions/logs; the mathematical identities require
the usual analytic, integrability, nonzero-denominator and positivity
hypotheses. A genuine provider must establish these rather than exploit
totalized values.

The existing LanglandsFamily can supply GRAND_RH only with an explicit
zero-preserving HistoricalFamilyCoverage adapter. No Dedekind-to-automorphic
implication or historical selected-family axiom is used by the new capstone.

## Exact work-check targets

Package: langlands-assembly
Toolchain: leanprover/lean4:v4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
Focused source: +LanglandsAssembly.GrandRHArithmeticSkeleton:leanArts
Focused type/axiom audit: +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
Capstone: LanglandsAssembly.GrandRHArithmeticSkeleton.GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL

Source preparation only; no native pass, no final certification, no
unconditional proof, no admission or binary publication claimed. New work
requires exact assigned E worker and an immutable request through private Test.
The old branch-specific serial two-core recipe does not authorize these new
targets. No assistant-local Lean, Lake, kernel audit, hashing, or fallback.
