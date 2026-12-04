# O2 — high-frequency shell-amplitude absorption

Status: on-paper conditional improvement; not universal admission.
Scope: d>=5, q=d-4, viscosity nu>0, native periodic mean-zero LH
witnesses. The previous capped receiver and its evidence status remain
unchanged. No compilation or final certification is claimed.

## 1. Independent spatial amplitude condition

For an actual velocity slice u write A(k)=|u_hat(k)|. Define
lambda_n=2^n, S_n={k:lambda_n<=rho(k)<2 lambda_n},

    L_n(u)=sum_(k in S_n) A(k),
    B_N(u)=sup_(n>=N) L_n(u)/lambda_n.

The supremum is nonnegative, allowed to be infinite. For the estimate
below assume B_N(u)<=B<infinity. This is a shell Fourier-l1 amplitude
condition, not an assumed critical Hilbert norm. For example, the
critical Besov shell supremum controls it by finite lattice counting:

    B_N(u) <= 5^(d/2) sup_(n>=N) lambda_n^((d-2)/2)
                                      ||u_hat|_(S_n)||_2.

Indeed each coordinate of k in S_n has modulus <2 lambda_n using
2*pi>=1, so #(S_n)<=(4 lambda_n+1)^d<=(5 lambda_n)^d.

Use the actual fixed cap m_R(k)=min(rho(k)^q,R^q), R>=1. At a
physical gradient time put

    d_R(k)=m_R(k) rho(k)^2 A(k)^2,
    D_n=sum_(k in S_n)d_R(k),   D_R=sum_n D_n.

The latter sum is finite at that time by the bounded-cap gradient
Parseval calibration. All zero modes are excluded.

## 2. Ordered high triads

Use the original signed transfer T(k,j)=2 Re <forceTerm(k,j),u_hat(k)>
with l=k-j. Its conservative symbol gives the pointwise bound

    |T(k,j)| <= 2 rho(k) A(j) A(l) A(k).

For the all-high mask rho(j),rho(l),rho(k)>K=2^N, all three shell
indices are >=N. Sort them as n<=r<=m, including ties. By the triangle
inequality for k=j+l and its rearrangements, the largest actual
radius is at most the sum of the other two. Thus r>=m-1: if both
smaller indices were <=m-2 their radii would each be <2^(m-1),
contradicting the largest radius >=2^m.

Write L=2^m, let a be the smallest-slot amplitude, and x,y the two
larger-slot amplitudes. Both larger-slot radii are >=L/2; the output
radius is <2L. For any positive s and c>=1, r_out<=c*s implies

    min(r_out^q,R^q) <= c^q min(s^q,R^q).

This comparison is uniform in R. Consequently, with M=min((2L)^q,R^q),

    m_R(k)|T(k,j)| <= 4 L M a*x*y
                    <= 2 L M a*(x²+y²)
                    <= (8*4^q/L)*a*(d_R(high_1)+d_R(high_2)).    (1)

For the last inequality M<=4^q times either high cap weight and
L²<=4 times either high squared radius. All terms are nonnegative.

Fix the smallest slot and its actual frequency. The two remaining
frequencies obey the same triad relation. As one of them ranges,
the other is an injective affine shift or reflected shift. This holds
for any of the three choices of smallest slot (j, l or k).
For an arbitrary finite selection of such triads with high slots
in S_r,S_m, summing (1) over that free frequency spends at most D_r+D_m.

Summing the smallest frequency over S_n gives the block bound

    sum_(block) m_R(k)|T(k,j)|
       <= 8*4^q B * 2^(n-m) (D_r+D_m).                (2)

The use of arbitrary finite subsets is important: there is no
unjustified interchange of the unrestricted infinite cubic sum.

## 3. Geometric summation

For fixed m and r in {m-1,m} (omit negative indices),

    sum_(N<=n<=r) 2^(n-m) <= 2.

There are at most six orderings of the three named slots; ties may be
overcounted because all majorants are nonnegative. Further,

    sum_(m>=N) sum_(r in {m-1,m}, r>=N) (D_r+D_m)
       <= 4 sum_(m>=N) D_m <= 4 D_R.

The same bounds hold for arbitrary finite block selections, by
enlarging to finite index prefixes. Combining them with (2),

    sum_(all-high) m_R(k)|T(k,j)| <= C_q B D_R,
    C_q = 384 * 4^q.                                   (3)

The absolute series on the left converges at every good gradient
time under B_N<=B. This follows by the nonnegative finite-sum
criterion, not by defining a divergent real series.

By the triad involution tau(k,j)=(k-j,-j), the all-high mask is
invariant, |T(tau)|=|T|, and the actual highCapWork is the convergent
half-difference of the two cap weights. Hence

    |highCapWork(d,q,R,2^N,u)|
       <= (1/2) sum_(all-high) (m_R(k)+m_R(k-j))|T|
       = sum_(all-high) m_R(k)|T|
       <= C_q B_N(u) D_R.                              (4)

No full kinetic equality or unrestricted cubic cancellation is
assumed. This estimate pays the all-high contribution using a
supremum of shell amplitudes, not their Hilbert sum.

## 4. Conditional route to the exact O2 admission receiver

For a fixed N>=0, consider the following late-window property
HighShellAmplitudeDepletion(d,nu,N):

  For every admissible a and every S0>0, there is a finite H>=S0+1
  such that every native LH path with datum a has a unit window
  [S,S+1] inside [S0,H] on which, for almost every t,

      for every n>=N, L_n(u(t))/2^n <= nu/(2 C_q).

The bound is a common pointwise bound on a full-measure set of times
in the chosen window. Since the shell indices are countable, it is
equivalent to the corresponding a.e. B_N bound.

At a.e. gradient time (4) gives |highCapWork|<=nu D_R/2, for each
fixed R>=1. The actual high work is measurable (countable sum of
measurable modal terms), and this bound gives genuine integrability
on the selected window because D_R is integrable. Multiply by w>=0
and integrate:

    highV <= (nu/2) capV.

Since kineticDefect>=0, the CappedHighDepletion premise from the
existing O2PeriodicCappedAdmission receiver follows with eta=1/2
and any epsilon>0. In fact the estimate holds at every cap radius,
not only cofinally. The receiver absorbs the mixed work using the
uniform late kinetic decay at the fixed K=2^N.

Thus HighShellAmplitudeDepletion(d,nu,N) implies the exact native
HilbertAdmission(periodic d,torusSq d (d-2),D,nu) for every D>0.
One may also allow N to depend on a by carrying the per-datum
receiver proof through with that fixed chosen band.

## 5. Strictly weaker spatial condition, not an unconditional theorem

The spatial shell-amplitude bound does not imply critical Hilbert
finiteness. To see the distinction, take disjoint high shells and
real solenoidal Fourier coefficients supported on one pair of
opposite frequencies per shell, with pair amplitudes
c*lambda_n^(-(d-2)/2), all other modes zero. Their H^1 norm is
finite for d>=5 (the shell contributions are O(lambda_n^(-q))),
the critical Hilbert sum diverges, while B_N is finite and can
be made arbitrarily small by choosing c small. The sequence defines
an actual real mean-zero divergence-free H^1 field, not a purported
solution. The same example has small critical Besov shell supremum.

Conversely, energy-class control alone does not bound B_N.
Populate O(lambda_n^d) modes in each of a sequence of high shells
with real transverse coefficients of common magnitude
proportional to b_n lambda_n^(1-d), chosen with opposite-frequency
reality. A fixed positive proportion of the lattice shell admits
this construction. Then L_n/lambda_n is comparable to b_n,
the H^1 shell energy is O(b_n^2 lambda_n^(-q)), and the critical
Hilbert shell energy is comparable to b_n^2. For q>0 choose e.g.
b_n=n, and start in arbitrarily high shells: the H^1 norm can be
arbitrarily small while B_N is infinite. This is a static spatial
obstruction, not a weak-solution counterexample.

Accordingly the new hypothesis is genuinely different from assuming
the critical Hilbert sum finite at each slice, but its uniform
late-window realization is still OPEN. It must not be inferred
from the established exponential kinetic decay or the unweighted
signed injection bound. Nor do we claim that the late-window
hypothesis is equivalent to, or logically weaker than, the
original HilbertAdmission assertion.

The next analytical step is to estimate the evolution of this
shell-amplitude supremum on actual trajectories. The elementary
block inequality and geometric summation can be formalized
separately before the native full transfer estimate.
