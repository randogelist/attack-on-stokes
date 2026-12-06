# Zeta(3): consequences of the refined enclosure

Branch: main. Target: B-Tier. Date: 2026-12-06.

This note gives exact mathematical consequences of the B7 enclosure.
Its native status is recorded separately in the
[cube-structure spine](ZETA3_CUBE_STRUCTURE_SPINE.md).
The statements below are paper derivations unless an exact accepted
Lean endpoint is identified there. No new arithmetic assumption is
treated as an established theorem.

Put r_n=determinantRoot(3,n), E_n=zeta(3)-r_n, and, for n>=1,

\[
L_n=\frac1{(n+1)^2(n+2)^2},\qquad
V_n=\frac1{n(n+1)^2(n+2)}.
\]

The refined strict enclosure is L_n<E_n<V_n. Define its center and radius

\[
c_n=\frac1{n(n+1)(n+2)^2},\qquad
\rho_n=\frac1{n(n+1)^2(n+2)^2}.
\]

Then L_n=c_n-rho_n and V_n=c_n+rho_n.

## 1. The next normalized coefficient is confined, not identified

For C_n=n(n^4E_n-1), exact rational simplification gives

\[
-6+\frac{23n^3+66n^2+68n+24}{(n+1)^2(n+2)^2}
<C_n<
-4+\frac{11n^2+18n+8}{(n+1)^2(n+2)}.
\]

The two correction fractions tend to zero. Hence

\[
\boxed{-6\le\liminf C_n\le\limsup C_n\le-4.}
\]

The center has the exact expansion identity

\[
n(n^4c_n-1)
=-5+\frac{17n^2+36n+20}{(n+1)(n+2)^2}.
\]

The corresponding radius at this scale is
n^5*rho_n=n^4/[(n+1)^2(n+2)^2], which tends to one.
Thus the center does not prove that the actual correction coefficient
equals -5, or even that this coefficient converges.

## 2. Individual adjacent increments now have matching order

Apply the enclosure at n and n+1 and subtract:

\[
L_n-V_{n+1}<r_{n+1}-r_n<V_n-L_{n+1}.
\]

The endpoints simplify exactly to

\[
\boxed{
\frac2{(n+1)^2(n+2)^2(n+3)}
<r_{n+1}-r_n<
\frac{2(3n^2+10n+9)}
 {n(n+1)^2(n+2)^2(n+3)^2}.
}
\]

In particular,

\[
\boxed{
2\le\liminf n^5(r_{n+1}-r_n)
\le\limsup n^5(r_{n+1}-r_n)\le6.
}
\]

This establishes the individual order n^(-5), beyond a dyadic block
estimate. It does not establish a limit of four.

To see the distinction, the abstract sequence

\[
E_n^*=c_n+\tfrac12(-1)^n\rho_n
\]

satisfies every strict refined interval. The positive lower bound on
L_n-V_(n+1) ensures it decreases. Nevertheless,

\[
n(n^4E_n^*-1)=-5+\tfrac12(-1)^n+o(1),
\]
\[
n^5(E_n^*-E_{n+1}^*)=4+(-1)^n+o(1).
\]

This is a counterexample to an inference from the enclosure alone.
It is not a countermodel of the actual reciprocal-cube moment equations.

## 3. Richardson cancellation is already strictly positive

This section's exact error endpoints, positivity, strict quintic upper
bound and denominator divisibility now have matching native work passes
in `OddZetaConditional.Zeta3RefinedRichardsonBridge`, source
`36de54fb83cbbd94f1c92353491af3eccffbdf5a`, on both E3 and E4.
See the [exact B8 receipt](ZETA3_REFINED_RICHARDSON_DUAL_NATIVE_PASS.json).
Sections 1, 2 and 4 retain their stated paper scope.

Use the uncorrected rational combination

\[
R_n=\frac{16r_{2n}-r_n}{15}.
\]

Its error is exactly

\[
\zeta(3)-R_n=\frac{16E_{2n}-E_n}{15}.
\]

The refined bounds at n and 2n therefore give

\[
\boxed{
\frac{4n-1}{15n(n+1)^2(n+2)(2n+1)^2}
<\zeta(3)-R_n<
\frac{16n^2+31n+16}
 {15n(n+1)^2(n+2)^2(2n+1)^2}.
}
\]

The lower numerator is positive for every n>=1. To compare the upper
endpoint with 4/(15*n^5), clear the positive denominator. The remaining
numerator is

\[
4(n+1)^2(n+2)^2(2n+1)^2-n^4(16n^2+31n+16)
\]
\[
=81n^5+292n^4+424n^3+308n^2+112n+16>0.
\]

Consequently,

\[
\boxed{0<\zeta(3)-R_n<\frac4{15n^5}.}
\]

This gives a strictly positive fifth-order error without the earlier
additional subtraction 1/(5*n^5).

Let q_n be the positive reduced denominator of r_n. Taking
D=lcm(q_n,q_(2n)) clears both roots, so 15*D clears R_n. Thus

\[
\boxed{\operatorname{den}(R_n)\mid15\operatorname{lcm}(q_n,q_{2n}).}
\]

This exact divisibility statement avoids an extra correction denominator.
It supplies no upper growth bound for the LCM or for the reduced
denominator of R_n. A proof that den(R_(n_j))=o(n_j^5) on an unbounded
subsequence would suffice for the usual positive-integer contradiction;
that arithmetic statement remains unproved.

## 4. A precise next analytic question

The pointwise limit n^5*(r_(n+1)-r_n)->4 is a genuine strengthening.
One sufficient new result would be eventual decrease of the actual
positive increments. Together with E_n~n^(-4), the elementary
monotone-density argument would then give the limit four.

Using the existing paper determinant increment identity

\[
r_{n+1}-r_n=\frac{\Delta_{n+1}^2}{S_nS_{n+1}},
\]

the required eventual monotonicity becomes

\[
\Delta_{n+2}^2S_n\le\Delta_{n+1}^2S_{n+2}
\quad\hbox{for all sufficiently large n}.
\]

Neither this finite determinant inequality nor the pointwise limit is
claimed here. The exact cubic Euler characterization identifies the
specific moment functional available for further work. It does not
automatically supply increment regularity or arithmetic cancellation.

Even the limit four would sharpen a lower denominator constraint, not
the required upper one: positivity of the rational increment would give
liminf lcm(q_n,q_(n+1))/n^5 >= 1/4. The independent irrationality route
still needs a theorem controlling reduced integer forms or cofinal
factorial residues.
