# BOUNDED_TURING_COMPLEXITY — finite-dimensional/domain-uniform reduction

**Status:** B-Tier paper derivation and uncompiled generic Lean receiving
spine. Not a native NSE or computable-analysis theorem, not an MMSM closure,
and not a certified theorem-binary. The frozen goal remains
MMSM_ALL_DIMENSIONS_BOTH_DOMAINS.

## 1. Exact target and scope

For every finite integer d >= 2, fix computable viscosity nu > 0. Put

- periodic: X = C-infinity_{sigma,0}(T^d);
- Euclidean: X = {a in intersection_{r>=0} H^r_sigma(R^d) :
  || |x| a ||_2 < infinity}, with the topology inherited from smooth Sobolev
  space (the first moment is a membership condition, not part of the name).

Use an effective dense sequence of smooth solenoidal approximants: rational
Fourier polynomials on the torus; on R^d, computably specified Schwartz
functions obtained by smooth compact-frequency approximations away from the
origin, solenoidal projection and real symmetry. Encode a smooth name by
indices of approximants p_j with ||a-p_j||_{H^j} <= 2^{-j} (equivalent fast
Cauchy representations are allowed).

X_{0'} = {a in X : a has such a name Turing reducible to 0'}.
X_low = {a in X : a has such a name of low degree, p' equivalent_T 0'}.

These are countable, dense classes (they contain the effective dense sequence),
not Hilbert spaces over the real field. A bound on the name's Turing degree
is not a runtime or complexity bound. For fixed computable viscosity, the
intended result is

  NSE(X) iff NSE(X_{0'}) iff NSE(X_low).

A stronger finite-horizon formulation is that every nonempty failure event
E_h = {a : T_max(a) <= h}, for rational h>0, contains a low-name member of X.
The theorem for all dimensions is a uniform metatheorem, not a claim that
every dimension has been natively instantiated.

For the repository's registered Euclidean Schwartz initial-data class,
regularity on the localized 0' core implies Schwartz regularity. It is not
claimed that regularity on the Schwartz 0' core alone suffices: NSE smoothing
does not generally preserve Schwartz tails. Unrestricted Euclidean H-infinity
without spatial localization is outside the present scope. Unit viscosity
suffices for the universal regularity problem by the usual time/velocity
rescaling; an individual noncomputable viscosity is not silently allowed in
an unrelativized effective-name argument.

## 2. Finite-horizon QUANTUM_EXCLUSION

Use the existing ActionProfile and the native criterion QE-PDE in
QUANTUM_EXCLUSION.md:

  A_n(a) = nu^{-3} integral_0^{min(n+1,T_max(a))}
                     ||u_a(t)||_{dot H^{(d-1)/2}}^4 dt,
  A_n(a) finite iff T_max(a)>n+1.

The Serrin continuation link is a native provider obligation. Finite-horizon
survival is used instead of global openness or eventual smallness, which
must not be assumed uniformly in high dimensions. The exceptional set is a
countable union of finite-horizon closed failure sets; it need not itself be
closed. No finite infinite-time action condition is imposed.

## 3. Effective survival lemma (paper route)

Take integer s > d/2+1. Use the mild equation in H^s_sigma and the bilinear
estimate

  ||B(u,v)||_{C([0,t];H^s)}
      <= C(d,s,nu) sqrt(t) ||u||_{C H^s} ||v||_{C H^s}

for t <= 1. This follows from the H^s algebra estimate and the heat/Leray
multiplier estimate ||e^{nu t Delta} P div||_{H^s -> H^s}
<= C_nu t^{-1/2}. Rational upper bounds on these constants and a rational
norm enclosure yield a contraction interval with a computable geometric
Picard error bound. Given a name of the initial datum, the fixed point and
the endpoint are computable in H^s on that interval.

Iterate local continuation using a dyadic time step chosen from a rational
upper enclosure of the current H^s norm, with enclosure excess at most one.
On every compact subinterval of an existing strong evolution the norms are
bounded, so such steps have a positive lower bound until the prescribed
horizon is exceeded. A successful search certifies T_max>h. If the maximal
life does not exceed h, a sound local solver cannot cross h.

Thus finite-horizon survival is effectively open relative to the smooth
representation once the computable multiplier, product, Picard and
continuation lemmas are supplied. Its complement is effectively closed.
This is the effective-openness obligation, not a solver already implemented
in Lean. It avoids any assumption of a uniform bound for all initial data.

## 4. Positive-time compactification (paper route)

At positive times sufficiently near zero, local analytic smoothing places
the evolution in an exponentially weighted Sobolev sector. Let |D| denote
the Fourier multiplier |xi| (or the corresponding torus frequency). For
a short interval 0<=t<=delta, use the norm

  sup_t ||exp(t|D|) u(t)||_{H^s}.

The inequality |xi|<=|eta|+|xi-eta| gives the same Sobolev product bound
for exponential weights. The heat estimate with weight exp((t-r)|D|)
and one derivative is bounded by C(d,s,nu)(t-r)^(-1/2) for 0<t-r<=1.
A local contraction in this weighted class supplies a strictly positive
analytic radius at a positive time. This is a paper-level derivation;
the actual quantitative constants and algorithms must be formalized.

For the Euclidean localization condition, write the heat/Leray derivative
multiplier as M_t(xi)=exp(-nu t|xi|^2) P(xi) i xi (with tensor indices).
Its norm is O(t^(-1/2)), and its first xi derivatives have bounded operator
norm uniformly for 0<t<=1: P(xi)xi in the tensor symbol is homogeneous
of degree one and Lipschitz across the origin, while differentiating
the heat factor yields a uniformly bounded t|xi|^2 exp(-nu t|xi|^2).
Plancherel and the product rule therefore give

  ||x M_t(D) F||_2 <= C t^(-1/2)||x F||_2 + C||F||_2.

Also ||x exp(nu t Delta)a||_2 <= ||x a||_2+C sqrt(t)||a||_2.
Using H^s -> L-infinity and ||x(u tensor v)||_2 <=
||u||_infinity ||x v||_2 gives local moment persistence by weighted mild
iteration (or a simultaneous contraction in H^s and weighted L^2).
This is an explicit proof route for the missing moment lemma; it does not
assert preservation of all Schwartz seminorms.

Consequently any failure a with T_max<=h yields, by shifting to a small
positive time t0<T_max, an analytic datum b=u_a(t0), with
T_max(b)=T_max(a)-t0<=h. In R^d this datum retains a finite first moment.
The shift need not be computable from arbitrary a: it is used only for
existential reach into one of the compact sectors.

## 5. Effectively compact sectors and low-basis extraction

Index sectors by positive integers m,k (pair them into Nat):

  K_{m,k} = {b solenoidal (and mean-zero on T^d):
      ||exp(|D|/k)b||_{H^s} <= m,
      and on R^d, || |x| b ||_2 <= m}.

A finite exponential norm controls all higher Sobolev tails by computable
bounds. On the torus finite Fourier projection supplies effective finite
nets. On R^d, the oscillator -Delta+|x|^2 has discrete Hermite spectrum:
the H^1 norm and moment bound control its quadratic form, so Hermite
truncations have an effective L^2 error bound. Quantize the finite
coefficients. To upgrade these nets to H^r, first apply a computably
specified smooth frequency cutoff to the centers and the data, with
H^r operator bound from L^2; the discarded data tail is bounded by the
exponential constraint. Apply the bounded solenoidal projection; the
resulting finite nets can have centers outside K. These constructions
give finite effective covers in every H^r and hence in the complete
smooth metric

  d_X(a,b)=sum_{r>=0}2^{-r-1} min(1,||a-b||_{H^r}).

Work in the ambient complete smooth space (before the moment restriction).
The sector inequalities are effectively closed: norms of increasing
bounded multiplier or spatial truncations are computable; their
suprema are lower semicomputable. Divergence and mean constraints are
closed, or may be built into the centers. Each sector is therefore
co-c.e. closed and effectively totally bounded.

Important correction: an arbitrary nonempty effectively closed compact
subset need not admit a total computable surjection from Cantor space.
Instead use a partial coding relation. For each k choose finite effective
nets with errors <=2^{-k-3}. Encode one net center per level by a finite
binary block. Reject invalid block indices and enforce consecutive
distance <=2^{-k-1} by closed conditions. Every valid sequence has an
effectively computable smooth limit, and every sector point has a valid
sequence. Require the limit to belong to K_{m,k} and to the chosen failure
set E_h. The resulting valid failing-code class is co-c.e. closed in
Cantor space. The fast convergence makes its limit computable from the
code. This does not require the sector to be computably overt.

If the class is nonempty, the Jockusch--Soare Low Basis Theorem supplies
a code p with p' equivalent_T 0'. Its decoded datum has a smooth name
computable from p and hence from 0', with a low name. It is in the
sector and fails at horizon h. Combining positive-time reach with this
extraction proves the proposed finite-horizon witness theorem, conditional
on the effective PDE and coding lemmas just specified.

All statements are uniform in finite integer d once the effective
constants and name constructions are supplied. The bound 0' does not
depend on d. The combined core across countably many dimensions and both
domains is countable. The stronger localized density statement holds
separately for closed finite-horizon failure sets, when the coding lemma
is localized to a closed metric ball inside a given basic open neighborhood
and the positive-time shift is chosen sufficiently small. Do not replace
this with a claim that the global failure union is closed.

## 6. FRONTKNOB as a totality layer

For each horizon n and sector m (including paired indices), let C(n,m,B)
be a decidable predicate for a valid finite survival certificate of budget B.
The exact required contract is

  (exists B, C(n,m,B)) iff (forall a in K_m, A_n(a) finite).

A possible native implementation enumerates certified survival
neighborhoods, then searches for finite covers of the effectively compact
sector. Co-c.e. closed sectors with explicit finite covers can be treated
as co-c.e. compact via the enclosing finite-branching code tree; emptiness
of the remaining closed code class has a finite compactness certificate.
Bounded search steps define a decidable certificate predicate. This is an
implementation specification, not an implemented verifier or a proved
numerical Fourier cutoff. Soundness and completeness must be verified.

Define FRONTKNOB_TOTALITY = forall n,m exists B C(n,m,B).
Under the certificate contract and reach lemma:

  FRONTKNOB_TOTALITY iff forall a in X forall n A_n(a) finite.

With the native QE-PDE bridge and low-basis extraction, the full target is

  FRONTKNOB_TOTALITY iff QE_FULL iff NSE(X) iff NSE(X_{0'})
                                      iff NSE(X_low).

FRONTKNOB is a computational closure layer *above* QUANTUM_EXCLUSION.
Totality is conjectural, not an established regularity proof. It can be
expressed as a Pi^0_2 statement when C is an actual recursive predicate.
A Bool-valued function in the abstract Lean receiver is not by itself
a proof of computability. No logical independence is asserted. Countable
finite certificates do not equate simulation with continuum evolution.

## 7. Continuum and CH (separate paper-level corollary)

For periodic data the ambient smooth space has cardinality c=2^aleph_0.
A single exceptional nonconstant mean-zero datum generates a translation
orbit of cardinality c, since its stabilizer is a proper closed subgroup
of the connected torus. Thus E is empty or has cardinality c, with no
assumption that global regularity is open.

Collapsing the nonempty global regularity domain to one point gives the
pointed quotient Z, with |Z|=1 or c. In ZFC,

  |Z| <= aleph_1 iff NSE or CH,
  not NSE implies (CH iff |Z|=aleph_1).

This is a cardinal classification, not an implication from CH to NSE.
If the arithmetic FRONTKNOB equivalence is formalized in ZFC, its truth
is unchanged by forcing; CH cannot provide new arithmetic consequences.
The independent real-code/Shoenfield route requires a precise coding
of the physical solution class. Neither CH nor its negation is assumed
in the low-basis proof.

The original arithmetic FRONTDOOR construction supplies inspiration for
binary coding, not a dependency that proves the NSE compactification.
The algebraic FRONTKNOB automorphism/gauge model is separate from the
computational totality definition used here.

## 8. Lean assembly and remaining inputs

The module QUANTUM_EXCLUSION.BoundedTuringComplexity imports the existing
Core. It implements generic receiving implications using explicitly
supplied coding, reach, low-basis and certificate hypotheses:

- horizon_failure_iff_core
- full_iff_core
- full_iff_frontknob_total
- NSE_BOUNDED_TURING_COMPLEXITY_DIMENSIONAL (all-cell receiver)

The code is prepared and uncompiled. The actual 0' and lowness predicates,
computability of names, effective local solution and continuation theory,
Gevrey sector reach, Euclidean moment persistence, effective compact
coding, Low Basis instantiation, QE-PDE, concrete certificate enumerator,
and all native per-cell instantiations remain separate obligations.
The registered Euclidean Schwartz class only receives the sufficient
localized-core implication. The MMSM fixed Gaussian law and selected GGH
representation gap are unchanged.

References:
- Jockusch and Soare, "Pi^0_1 classes and degrees of theories",
  Transactions of the AMS 173 (1972), 33--56.
- Hirschfeldt, Slicing the Truth, section on basis theorems:
  https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf
- Chernyshenko, Constantin, Robinson and Titi, "A posteriori regularity
  of the three-dimensional Navier--Stokes equations from numerical
  computations", J. Math. Phys. 48 (2007), 065204,
  https://doi.org/10.1063/1.2372512 (classical 3D precedent, not a
  reference for the entire dimensional computability result).
- Existing project QE-PDE interface: QUANTUM_EXCLUSION.md.

No worker assignment, request submission, local Lean/Lake run, kernel
audit, explicit hashing, work pass, final certification, database
admission, published binary, or provider pin change is claimed.
