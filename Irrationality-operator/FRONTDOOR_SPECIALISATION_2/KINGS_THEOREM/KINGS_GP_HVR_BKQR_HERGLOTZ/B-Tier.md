# KINGS_GP_HVR_BKQR_HERGLOTZ

Branch: main
Classification: B-Tier analytical construction; not native-verified.
Scope: additive companion to KINGS_THEOREM, not a replacement of KX01–KX07,
ROYAL_COURT_IDENTITIES, or the project goal.
Inspected parent: dc23c11e3e2e095a3203befef69394178e430724.
Workflow observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78;
no new consumer pin adoption.

## Exact theorem target

For every integer b >= 2, sigma in [0,1], and FRONTDOOR admissible code c,
the full deformed primitive Dirichlet L-coordinate family admits compatible
positive operator-valued Hausdorff moment, GP trace, BKQR difference and
Herglotz resolvent representations. The trivial-character moments alone
uniquely recover the underlying positive measure and the code (for fixed b).
The representations have exact cutoff identities and a reversible convergence
rib on finite positive measures on [0,1].

This is a representation theorem for every admissible code, independent of
the KINGS transcendence-degree hypothesis. When the original KINGS theorem
is available, its exact conclusion transports to the original coordinates
read from these representations, retaining x as a generator and preserving
the original exceptional set. No assertion of new algebraic independence,
RH, prime-pair positivity, sharp prime-counting error or any Challenger
follows from moment positivity.

## KH01: exact Dirichlet deformation

Use the unchanged definitions in ../../Endpoint_uncompiled.lean and
../../../Frontdoor/Definitions.lean. Write d_j = denom b j and
a_j = c_j/d_{j+1}. Since d_{j+1}=d_j ratio(b,j), the admissible digit bound
and weight(b,sigma,j)>=1 imply 0<=a_j<=1/d_j. For b>=2,
d_j>=2^(j+1), hence sum_j a_j<=1.

For t in [0,1] put w_c(t)=1+sum_{j>=0} a_j t^(j+1).
This power series converges uniformly on [0,1], is analytic on the open
unit disk, and satisfies 1<=w_c(t)<=2. For n>=1 set t_n=n^(-2),
W_c(n)=w_c(t_n), and p_n=W_c(n)n^(-3).

For every primitive character chi and k>=1, the exact existing FDSP2
coordinate is

    L_chi,k(c) = L(chi,2k+1)
                  + sum_{j>=0} a_j L(chi,2k+2j+3)
                = sum_{n>=1} chi(n) W_c(n) n^(-2k-1).

The double series is absolutely convergent since |chi(n)|<=1 and its
absolute sum is bounded by zeta(2k+1)(1+sum_j a_j). Thus the interchange
does not require RH or an unproved Dirichlet-series continuation.

## KH02: HVR and GP

Define mu_c = sum_{n>=1} p_n delta_(t_n). It is a finite positive Borel
measure on [0,1] with zeta(3)<=mu_c([0,1])<=2 zeta(3), and p_n>0 for all n.
Let chi_0 be the primitive trivial character of modulus one. Define
m_r = L_chi_0,r+1(c), r>=0. Then

    m_r = integral t^r dmu_c = sum_n p_n t_n^r.

On ell^2(N_{>=1}) define T e_n=t_n e_n and D e_n=p_n e_n.
T is a compact positive contraction, D is positive trace class, and
D commutes with T. For all r>=0,

    Tr(D T^r) = m_r.

In particular the zeroth moment uses D, not Tr(I). The operator D T^r is
trace class even for r=0. This is the exact GP/HVR coordinate equality.

## KH03: BKQR and infinite Hankel rank

For r,s>=0 define

    B(r,s)=sum_{j=0}^s (-1)^j binom(s,j) m_(r+j)
          = integral t^r (1-t)^s dmu_c >= 0.

The s=0 and s=1 rows are the BKQR positive and first-difference towers;
all higher rows follow by the binomial theorem. In fact B(r,s)>0 because
p_2>0 and 0<t_2<1. The Hankel matrices H_N=(m_(i+j))_{0<=i,j<=N} are
strictly positive definite: for any nonzero vector v,
v* H_N v=integral |sum_j v_j t^j|^2 dmu_c>0. A nonzero polynomial has
only finitely many roots, whereas all infinitely many t_n carry mass.
Thus rank H_N=N+1. The same argument applies to the first-difference
Hankel tower using (1-t)mu_c, since n>=2 still gives infinite support.

## KH04: Herglotz and exact inverse

For z outside [0,1] define

    F_c(z)=Tr(D(T-zI)^(-1))=integral (t-z)^(-1) dmu_c(t).

This is analytic off [0,1] by locally uniform absolute convergence;
Im F_c(z)=(Im z) integral |t-z|^(-2) dmu_c(t)>0 on the upper half-plane.
For |z|>1 the uniformly convergent geometric expansion gives

    F_c(z)=-sum_{r>=0} m_r z^(-r-1).

Thus F determines all m_r by the Laurent expansion (or analytic
continuation from the upper half-plane), and the sequence m determines F.
The moments determine mu uniquely: polynomials are dense in C([0,1])
and finite Borel measures agreeing on all continuous functions agree.
The BKQR zeroth difference row recovers m; the GP trace sequence equals m.

More explicitly the atoms can be recovered in descending order of t_n:

    p_n = lim_{r->infty} n^(2r) (m_r - sum_{h<n} p_h h^(-2r)).

The error is at most ((n/(n+1))^(2r)) sum_{h>n}p_h, which tends to zero.
Then w_c(t_n)=n^3 p_n. If two admissible codes give the same moments,
their analytic w functions agree at the infinite sequence t_n->0, hence
are identical by the identity theorem, their Taylor coefficients a_j agree,
and their codes agree for the fixed base b. This is exact identification,
not a numerical stability claim or an algebraic-field generation claim.

## KH05: all primitive characters, positive matrix realization

A complex character does not generally give a positive scalar measure.
For each finite list chi_0,chi_1,...,chi_l containing the trivial character,
put u_n=(chi_i(n))_i and

    M_c = sum_n p_n u_n u_n* delta_(t_n).

This is a finite positive semidefinite matrix-valued Borel measure. For each
r>=0 its moment matrix is

    A_r = sum_n p_n t_n^r u_n u_n*,

with (i,0) entry exactly L_chi_i,r+1(c). Let B:C^(l+1)->ell^2 send the i-th
basis vector to (sqrt(p_n) conjugate(chi_i(n)))_n. B is Hilbert–Schmidt;
B* T^r B=A_r gives the positive operator realization. Equivalently entries
are trace moments of the trace-class diagonals with entries
p_n chi_i(n) conjugate(chi_j(n)). Matrix finite differences
sum_j (-1)^j binom(s,j) A_(r+j) are PSD by the same integral identity.
The matrix resolvent G(z)=B*(T-zI)^(-1)B has PSD imaginary part for Im z>0,
and its Laurent coefficients recover every A_r. These blocks are compatible
under restriction to sublists retaining chi_0. Thus the original countable
family is recovered by the principal-column entries without asserting scalar
Herglotz positivity for nonprincipal characters. Strict scalar Hankel rank
is not an assertion that every matrix block is strictly positive definite.

## KH06: finite cutoffs and convergence equivalence

Use mu_c,N=sum_{n<=N}p_n delta_(t_n), and restrict the operators to n<=N.
All GP/HVR coordinate identities and BKQR difference identities hold
exactly at each cutoff. The uniform tail bounds (N>=1) are

    mu_c([0,1])-mu_c,N([0,1]) <= 2 sum_{n>N} n^(-3) <= N^(-2),
    |m_r-m_r,N| <= N^(-2),
    |B(r,s)-B_N(r,s)| <= N^(-2),
    |F_c(z)-F_c,N(z)| <= N^(-2)/dist(z,[0,1]).

They also bound individual matrix entries; finite-block operator-norm
bounds incur at most the block dimension. These bounds imply convergence
locally uniformly off [0,1].

More generally, for any sequence of finite positive measures nu_N on [0,1]
and fixed finite positive nu, all moment convergence to nu is equivalent
to weak convergence against continuous functions: the zeroth moment
bounds total masses, and polynomials approximate continuous functions.
Weak convergence implies pointwise Cauchy-transform convergence on C_+
and local uniform convergence there, using the bounded masses and uniform
equicontinuity on compact subsets. Conversely pointwise transform
convergence on C_+ bounds the masses since
Im F_nu_N(i)=integral 1/(1+t^2) dnu_N >= nu_N([0,1])/2.
By compactness of bounded positive measures on [0,1], each subsequence has
a weakly convergent further subsequence. Its transform is the target
transform by continuity of (t-z)^(-1), and hence its limit is nu by moment
uniqueness. This proves weak convergence. The BKQR plus and first-difference
convergence is equivalent to moment convergence because the plus tower
is the moment tower and differences are continuous linear combinations.
For the matching GP trace realization the GP statement is exactly moment
convergence. This is a genuine convergence equivalence, not just four
simultaneously true propositions at the canonical cutoff.

## KH07: Master interface and assembly

The finite and target GP traces coincide exactly with the corresponding
HVR moments. This gives the coordinate identity used by the existing
MasterPackage.GPTraceMomentRib.GPTraceHausdorffIdentification when applied
to a matching sector-indexed realization. The difference tower agrees
with MasterPackage.MomentBKQRRib.derivedBKQRData. The analytic transform
convergence proof supplies a reversible Herglotz rib on the natural domain
C_+ (or C \ [0,1]). The existing generic HerglotzAt quantifies over all
complex z; a domain adapter is required, not an assertion of finite
analytic values at support poles. The current Master V16 marked coordinates,
target profiles and arithmetic sector identities require separate exact
identification; they have not been equated with these King moments.

The resulting analytical root is KINGS_GP_HVR_BKQR_HERGLOTZ:
    deformed Dirichlet coordinates
      <-> matching GP trace moments
      <-> HVR moments of the positive measure
      <-> BKQR difference towers
      <-> Herglotz resolvent on its analytic domain,
where the scalar equivalences are exact and finite character blocks recover
the full original family by their principal columns.

The original KINGS theorem's field includes the parameter x. Any field-level
transport retains x explicitly; the analytic recovery of x does not assert
that it is algebraic over the moment field. Infinite Hankel rank does not
imply infinite transcendence degree. None of the six Master AHVR sectors
is inhabited by this representation construction.

Sources: existing FDSP2 endpoint and FRONTDOOR definitions at the inspected
parent; MasterPackage/GPTraceMomentRib.lean, MomentBKQRRib.lean,
FiveFormulations.lean, and the root README V16 frontier at that parent.

## Evidence and next formal work

KH01–KH07 have the analytical derivation above. This is B-Tier paper
construction, not Lean source, a native work pass, A-Tier certification,
database admission, or a published theorem binary. No existing endpoint,
default library, theorem evidence, workflow pin, or project goal changed.
No compiler assignment, local Lean/Lake/kernel audit, request submission,
or polling. Formal work should first reuse the pinned FDSP2 definitions,
then implement KH01–KH06 in an opt-in companion module; KH07 remains an
interface construction and must preserve the separate AHVR obligations.

## GP quaternionic cyclotomic companion

The extensive B-Tier cross-inference is recorded in [GP_QUATERNIONIC_CYCLOTOMIC_B_TIER.txt](GP_QUATERNIONIC_CYCLOTOMIC_B_TIER.txt). It connects the three sech-GP endpoint channels to the quadratic characters of Q(zeta_8), the Dedekind zeta factorization, the KINGS L=8 split-prime fibre, the split-prime OZI criterion, and the prime-ideal heat operator. It keeps the continuous sech-GP measure distinct from the existing discrete FDSP_2/KINGS measure, and separates exact identities from the conditional Dedekind-RH consequence and open KGRH/arithmetic transfers. Source-only B-Tier; no native verification or evidence promotion is claimed.

## Strong KGRH centered Mellin tail bridge

The cross-branch derivation is recorded in [STRONG_KGRH_CENTERED_MELLIN_TAIL_BRIDGE_B-TIER.txt](STRONG_KGRH_CENTERED_MELLIN_TAIL_BRIDGE_B-TIER.txt). It connects the von Mangoldt positive matrix measure, its centered 5/4 Mellin-tail criterion, and the existing OZI second-order mixed phase/von-Mangoldt receiver. It explicitly preserves the open identification with the frozen Ramanujan H_2 receiver; no automatic equivalence is claimed. Source-only B-Tier; no native verification or evidence promotion is claimed.
