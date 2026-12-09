# KINGS_LINKS_MASTER_EQUIVALENCE

Branch: main. B-Tier analytical companion; no native verification.
Inspected mathematical donor: 2329e45373d6bd93722f5973b34852517619c9fd.
Publication base: 52ac2d138f4c0fa067c5d99f140c13e7f19c3683.
Provider observation: workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78.
Original King, FDSP2, Royal Court and Master targets are unchanged.

## Root and exact scope

For b>=2 and any original admissible King code c, put
p_c(n)=W_c(n)/n^3, t_n=n^(-2), n>=1. Li_01 gives
n^(-3)<=p_c(n)<=2 n^(-3). Use the exact V39/V40 Master coordinates
specified below. The Master AHVR law is equivalent to convergence
of a genuine King-weighted compact moment carrier and to vanishing
of a single nonnegative Herglotz error probe. This is a new Master
predicate, NOT an assertion that the original King transcendence
degree statement implies Master. The V39/V40 donor modules are
prepared uncompiled source, not native-certified results.

## Li_13: bounded invertible readout

Define h(y)=(1+y/(1+|y|))/2 in (0,1).
Its inverse is h^(-1)(u)=(2u-1)/(1-|2u-1|).
For any real array v=(v_j)_(j>=0) define

    mu_(c,v)=sum_(n>=1) p_c(n) h(v_(n-1)) delta_(t_n).

Its mass is at most 2 zeta(3), uniformly over c and v. Let mu_c be
the original King measure (Li_02) and F the Cauchy transforms.
At isolated t_n the ratio of residues of F_(c,v) and F_c gives
h(v_(n-1)); applying h^(-1) recovers the raw coordinate. Thus the
pair (mu_c,mu_(c,v)) retains the code at fixed b by Li_04 and every
encoded coordinate. This can be made a diagonal positive matrix
measure. The original primitive-character blocks remain separate
and unchanged. Positivity and infinite Hankel rank of mu_(c,v)
hold even for failed Master data; neither proves Master.

## Li_14: true moment transport

For arrays v_(X,j) and target v*_j let mu_X,mu* be the above
measures at the same fixed c. The total variation norm is

    D_c(X)=||mu_X-mu*||_TV
          =sum_(n>=1) p_c(n)|h(v_(X,n-1))-h(v*_(n-1))|.

Coordinatewise convergence implies D_c->0 by dominated convergence
under 2/n^3. Conversely each individual normalized error is bounded
by n^3 D_c; continuity of the inverse h gives convergence of every
raw coordinate. In addition these conditions are equivalent to
all true Hausdorff moments converging, weak convergence, and
pointwise (or locally uniform) analytic Cauchy-transform convergence
on the upper half-plane. TV convergence implies all the latter;
moment convergence implies weak convergence by polynomial density
and the uniform mass bound. Weak convergence recovers every mass
using a continuous bump at an isolated t_n excluding all other
atoms. The reverse Cauchy-transform implication is Li_06. Thus the
moment-power index is not confused with the raw task index.

Tail mass and tail error after n=N are each <= N^(-2), N>=1.
For each fixed target u*=h(v*_j), set delta=min(u*,1-u*)/2>0.
When the normalized error <=delta, the inverse has Lipschitz
constant <=1/(2 delta^2) on the relevant interval. Hence
|v_(X,j)-v*_j| <= (j+1)^3 D_c(X)/(2 delta^2).
These are spectral truncation and local readout estimates,
not a bound on the arithmetic convergence rate in X.

## Li_15: actual Master coordinates

The literal sources in sieg-und-heil/MasterPackage are
GlobalOnePointDefectV39_uncompiled.lean,
ProviderFreeAtomicMasterV39_uncompiled.lean, and
ProviderFreeSingleHerglotzV40_uncompiled.lean.
Use providerFreeTower U AX, with v_(s,X,j)=moment s X j and
v*_(s,j)=targetMoment s j. By
PROVIDER_FREE_ALL_SECTOR_AHVR_IFF_GP and Li_14 the actual
six AHVR sectors correspond to true King moment convergence.

For one packed root, use packedMoment U AX X j and packedTarget U AX j.
V40 interleaves the four retained V39 sectors:
zeroLine, onePoint, affineCorrelation, goldbachReflection.
MASTER_AHVR_IFF_PROVIDER_FREE_GP_FOUR and
PROVIDER_FREE_GP_FOUR_IFF_PACKED give the existing six-to-four and
four-to-packed equivalences. The donor V39 derivation obtains
affineTail and twinPair from affine correlation via its existing
singular-series and prime-power stripping construction.

The global Cayley defect and global persistent sharp-error defect
are already intrinsic in the donor, with full original quantifiers.
They are noncomputable and are not finite arithmetic observations.
No countable enumeration of arbitrary universal L-family objects
or compactly supported real test functions is required.
No assertion is made that either global defect vanishes.

## Li_16: single positive Herglotz probe

Set eta_(c,X)=sum_n p_c(n)|h(v_(X,n-1))-h(v*_(n-1))| delta_(t_n)
and G_(c,X)(z)=integral (t-z)^(-1)d eta_(c,X)(t).
This positive error measure has mass D_c(X); its transform is
analytic and Herglotz on C_+. At i,

    Im G_(c,X)(i)=sum_n p_c(n)|...|/(1+t_n^2)
    D_c(X)/2 <= Im G_(c,X)(i) <= D_c(X).

Thus vanishing of the scalar probe is exactly packed convergence.
There is no cancellation; G is not F_X-F*. The spectral cutoff
error is <=N^(-2). Because n^(-3)<=p_c(n)<=2n^(-3), D_c and this
probe are comparable to the undeformed versions with constants
1 and 2. Convergence for one admissible code is equivalent to
convergence for all, uniformly over admissible codes, paired with
the same-code target (assuming the admissible class is nonempty).

## Li_17: Master assembly

The resulting positive carrier M^K.moment(s,X,r)=integral t^r
d mu_(c,v_(s,X)), with the analogous target, is a literal
HausdorffMomentData candidate. Its GP is trace of a diagonal
trace-class operator times T^r; HVR and BKQR are the moments and
differences from Li_02–Li_03. Li_09 and Li_10 provide actual
finite Bernstein reconstruction with common mass bound 2 zeta(3)
and the marked V16 data adapter. The marked function on all C
is not asserted analytic there; its unmarked C_+ restriction is
the analytic transform.

Therefore the on-paper chain is
    MASTER_AHVR
      <-> raw V39 six-sector convergence
      <-> true King GP/HVR/BKQR/Herglotz convergence
      <-> V40 packed four-coordinate convergence
      <-> D_c(X)->0
      <-> Im G_(c,X)(i)->0.
The existing V39/V40 master receiver gives all six Challenger
exits IF the last law is proved. It does not prove that law.

Formal companion in sieg-und-heil/MasterPackage/
KingsLinksMasterMerge_uncompiled.lean: generic positive summable
weights and a bounded absolute loss, exact V40 receiver. The
formal loss uses squash y=y/(1+|y|), hence equals 2D_c when the
King weights are supplied. Its positivity/summability conditions
are ordinary mathematical assumptions, supplied on paper by
Li_01 for the exact King weights. Concrete cross-package King
instantiation, compact moment and single-probe proofs remain
formalization work. No Lean compilation or kernel audit ran.

Evidence: B-Tier analytical transport with an uncompiled Lean
candidate; no Challenger closure, no native pass, final
certification, database admission or published binary. Original
theorem statements and previous evidence unchanged. No worker
assignment, request, polling, or provider pin change.

## Successor obstruction layer

[Li_18–Li_21](DIGIT_OBSTRUCTION.md) derives the exact single-digit gap, fixed-sector floors and same-field orbit obstruction. The scalar convergence law is still unproved.
