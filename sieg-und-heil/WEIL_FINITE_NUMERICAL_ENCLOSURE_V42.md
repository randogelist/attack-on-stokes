# V42 — finite spectral numerical enclosures

Status: B-Tier on-paper analysis and uncompiled Lean receivers. The source
does not certify a zero table, numerical interval arithmetic, the classical
explicit formula, or any cofinal twin-prime statement.

## 1. Kernel stability and complete finite windows

Write d=isolationRadius(n), w=log(n), h=realTest(n), and
k_M(t)=compactCutoff(M,t)*h(t), for n>=2.
The integral representation sinc(x)=integral_0^1 cos(s*x) ds holds also
at x=0. The cosine difference is bounded by the difference of its
arguments, so |sinc(x)-sinc(y)|<=|x-y|. Since |sinc|<=1, its square
has Lipschitz bound 2. Thus h has amplitude d/pi and Lipschitz
bound (d/pi)*(d+w). The cutoff has amplitude 1 and Lipschitz bound 1.
The actual compact test has the global bound

    |k_M(t)-k_M(u)| <= (d/pi)*(1+d+w)*|t-u|.

Every zero with nonzero multiplicity and |t|<M+1 must belong to the
complete finite set S. Its complement makes zero contribution. Thus
the actual compact zero statistic is exactly sum_(t in S) m(t) k_M(t).
Merely finding many approximate roots does not establish completeness.

Let the approximated multiplicity and kernel value be w_hat and v_hat,
with errors e_w and e_v. Include the ordinate enclosure rho in e_v
by adding L_n*rho to the error at the approximate center.
The term error is bounded by

    (|w_hat|+e_w)*e_v + e_w*|v_hat|.

Sum over S. Add the independently certified errors in the pole term
and 1/(2*pi) times the archimedean integral. Denote the resulting
input error by e_I and its approximate value by I_hat. If s_hat is
the approximate normalization and e_s its error, the final readout
radius is

    (|s_hat|+e_s)*e_I + e_s*|I_hat|.

These formulae are the V42 finite packet receiver. If the last radius
is at most 1/16 at every coordinate in [2,X+2], it supplies V41's
WindowNumericalError at the common height (X+2)^2. The real-valued
Lipschitz constants and pi in the budget must also be enclosed in an
actual rational interval implementation.

## 2. Archimedean integral: explicit on-paper truncation and quadrature

The literal integrand in the source is
h_n(t)*Re psi(1/4+i*t/2), with psi the digamma function.
Use the classical partial-fraction expansion (NIST DLMF 5.7.6,
https://dlmf.nist.gov/5.7.E6). Put a=1/4, y=t/2 and

    D(t)=-gamma + sum_{k>=0} [1/(k+1)-(k+a)/((k+a)^2+y^2)].

For k>=K>=2 the absolute value of a summand is at most
(3/4)/k^2 + y^2/k^3. Consequently, on |t|<=H, the error from
keeping 0<=k<K is bounded by

    3/[4(K-1)] + H^2/[8(K-1)^2].

An independent enclosure of Euler's constant is required.

For a convenient global bound, |psi(a)|<=6 follows by isolating
k=0, using 0<=gamma<=1 and sum_{k>=1} k^-2<=2.
Moreover

    D(t)-psi(a)=sum_{k>=0} y^2/((k+a)*((k+a)^2+y^2)) >= 0.

The k=0 term is at most 4. With J=max(1,ceil |y|), the sum over
1<=k<=J is at most 1+log J and the remaining sum at most
y^2/(2J^2)<=1/2. Hence

    |D(t)| <= 12+log(2+|t|).

The existing Weil envelope gives |h_n(t)|<=envelope(n)/(1+t^2).
For H>=1, log(2+|t|)<=log(3|t|) outside [-H,H]. Integrating
the resulting t^-2 majorant explicitly gives

    integral_{|t|>H} |h_n(t) D(t)| dt
        <= 2*envelope(n)*(13+log(3H))/H.

In the correction, multiply this bound by 1/(2*pi).

For quadrature on [-H,H], termwise differentiation of the partial
fraction series is justified by uniform summable derivative bounds
on compact intervals. Its differentiated summand is
y*(k+a)/((k+a)^2+y^2)^2. Its absolute value is bounded by
(H/2)/(k+a)^3. Since sum_{k>=0}(k+1/4)^-3<=66, we obtain
|D'(t)|<=33H. Thus an explicit Lipschitz constant for the integrand is

    L(n,H)=(d/pi)*( (d+w)*(12+log(2+H)) + 33H ).

On J equal subintervals of [-H,H], the composite midpoint rule for
the exact integrand has error at most L(n,H)*H^2/J: integrate the
Lipschitz distance to the midpoint on each cell.
If the approximate integrand values have certified uniform error eta,
add 2H*eta. The finite digamma series truncation bound above, and
interval errors in its evaluation, give a separate contribution to
eta. Add the explicit exterior tail bound to obtain a full integral
radius. These on-paper estimates are not yet native Lean proofs or
an implemented quadrature routine.

## 3. Evidence boundary

The Lean modules prove the kernel stability and the finite error
receivers at source-candidate level. The digamma estimates in section
2 are an on-paper route to supplying the integral_error field.
Zero-list completeness, all local numerical enclosure certificates,
the V41 explicit zero-count bound, principal RH and the Weil formula
remain explicit. Cofinal simultaneous positive lower readouts still
have precisely TPC strength. No prior evidence flags or pins changed.
