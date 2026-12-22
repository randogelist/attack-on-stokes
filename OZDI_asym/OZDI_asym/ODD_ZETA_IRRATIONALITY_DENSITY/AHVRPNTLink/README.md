# AHVRPNT and selected RH descent

The entry point is [main.lean](main.lean) in the namespace
`Secondgen.Admission.OddURH.AHVRPNTLink`. All files here use the existing
`OZDI_asym` package and its pinned dependencies. The parameter `A` is the
Artin holomorphy datum of the supplied realization.

## What to apply

| Goal | Declaration | Inputs that matter |
| --- | --- | --- |
| RH01, RH02, RH22 | `CanonicalProviders.selected_direct` | Selected URH |
| RH03, RH04, RH05 | `AHVRPNTLink.three` | Selected URH and one route per residual field |
| RH06 | `DedekindVarying.selected_finite` | Selected URH and one local finite Hecke presentation of zeta |
| RH07 | `AHVRPNTOrders.line` | Artin realization and a packet of all-level Dirichlet factors |
| RH08 | `AHVRPNTLink.artin` | Same realization and packet, expansions for its nonprincipal primitive factors, signed moment test |
| RH10, RH18 | [AHVRPNTSelected.pair](../AHVRPNTSelected.lean) | Selected URH and the Dedekind-to-Hecke and Hecke-to-Grand zero covers carried by `DownwardProviders` |
| RH18 separately | `AHVRPNTSelected.grand` | Selected URH and a selected-family extension with a principal index |

`results_iff` combines these eleven predicates under the displayed
structural inputs. Extracting the two conditions from the bundle uses
URH in RH22 and the signed test equivalence for RH08. The separate
`artinProvider` gives `ArtinRegularitySupply` from the realization,
factorization, expansions and passing tests.

`main` applies `selected_urh_iff_xi`. This
requires the motivic cover, matched AHVRPNT extension, prime statistic
identity, resolvent decompositions, factorizations away from the principal
index and the principal xi germ. The remaining right-hand side consists of
the corresponding factor bounds and the Artin moment tests.

The family declaration `RHAX00_FAMILY_DATA` supplies the selected data.
The theorems do not construct its extensions, covers, packets or realizations.
An arbitrary Artin representation need not come with a factorization over
Dirichlet characters of the rationals. A general Hecke factorization over
number fields would require further work.

## A prime test with a half-unit margin

Write the signed packet as primitive characters indexed by a finite set
with integer exponents $e_i$. For a continuous test $f$ of compact support
with $0\leq f\leq 1$, let $S_X(f)=\sum_i e_i R_i(X,f)$, where $R_i$ is the
historical prime-power statistic or its prime-moment version. Both retain
the completion corrections in the source package.

For $X\ge 2$ set $a_X=(\log X)^{-1/2}$ and $w=2+it$. The sharp version
uses the prime powers up to $X$ and the same width. In the moment version $X$ sets the width
$a_X$. Each moment is an absolutely convergent series at $w$,

$$
 M_{\chi,k}(w)=\sum_{n\ge1}\chi(n)\Lambda(n)(\log n)^k n^{-w}.
$$

With $C_\chi$ the package's `eulerCorrection`, the moment statistic is

$$
 R_\chi(X,f)=\frac{1}{\pi}\int_{\mathbb R} f(t)\,
 \Re\sum_{k\ge0}\frac{(a_X-3/2)^k}{k!}
 \left(C_\chi^{(k)}(w)-(-1)^k M_{\chi,k}(w)\right)\,dt .
$$

This distinction matters for computation. The moment theorem supplies
no error bound for truncating either series at a finite index.

Given reconstruction for the factors, [AHVRPNTTest.criterion](../AHVRPNTTest.lean)
proves the equivalence

$$
\left(\forall t,\; \sum_i e_i m_i(t)\geq 0\right)
\quad\Longleftrightarrow\quad
\left(\forall f,\; \forall N,\; \exists X\geq N,\; S_X(f)>-1/2\right).
$$

Here $m_i(t)$ is the completed multiplicity at $1/2+it$.
[AHVRPNTOrders](../AHVRPNTOrders.lean) identifies the signed sum with the
actual meromorphic order for the Artin realization. Passing to primitive
characters preserves order in the strip. Repeated factors and cancellations
at the same ordinate remain in the signed sum.

For each fixed test, reconstruction gives the limit
$\sum_t f(t)\sum_i e_i m_i(t)$. A negative signed order is at most $-1$.
[AHVRPNTAtoms](../AHVRPNTAtoms.lean) constructs one compact test equal to
one at that height and zero at every other contributing height in the
packet. The limit for this test is at most $-1$, so eventually every
larger value of $X$ fails the half-unit test. The opposite direction follows from
nonnegativity of the limiting measure. No rate or joint limit is used.

[AHVRPNTArtin](../AHVRPNTArtin.lean) provides both tests under the historical
`AHVR.ArithmeticHilbertVectorResolvent` premise.
[AHVRPNTLocal](../AHVRPNTLocal.lean) reduces the moment version to
regularized expansions of the nonprincipal characters present in each
packet. Conductor one uses the existing principal witness. No invocation
of the separate `ahvrpntUnconditional` axiom is needed.

## Dedekind and principal specializations

[AHVRPNTDedekind](../AHVRPNTDedekind.lean) assigns signs $+1$ to the
numerator and $-1$ to the denominator. In the combined theorem both the test and the local expansions are required
only for rows with a critical-line denominator zero. This suffices for
the local order balance. [Spine/Packets.lean](Spine/Packets.lean) uses the
literal Dirichlet line theorem, Euler agreement, meromorphicity and the
gamma equation to construct a continuation in this case. The older
cofinal class-row and selected finite-Hecke routes remain available.

[AHVRPNTActivity](../AHVRPNTActivity.lean) gives a positive principal
reading at each odd anchor. For all sufficiently large windows, each
fixed window eventually sees prime moments above half that reading.
[AHVRPNTPrincipalZero](../AHVRPNTPrincipalZero.lean) identifies a nonzero
critical trace with existence of a marked critical-line zero at the same
index. Its `one_anchor` theorem needs the prime-limit match for **every**
window at one fixed odd anchor. That anchor need not equal the zero's
height. The conclusion leaves possible additional off-line zeros open.
The separate xi equivalence in `main` uses decompositions for all
indices and anchors.

## Conductor-one check

[AHVRPNTCalibration](../AHVRPNTCalibration.lean) treats any finite packet
of principal primitive characters. The moment test holds exactly when
the sum of the signed exponents is nonnegative. The positive principal
reading ensures that at least one multiplicity is positive, which is
needed for the converse. No nonprincipal expansion is required in this
case. For other packets the sharp and moment tests can also be compared
using the local expansions and the individual boundary prime estimates.
