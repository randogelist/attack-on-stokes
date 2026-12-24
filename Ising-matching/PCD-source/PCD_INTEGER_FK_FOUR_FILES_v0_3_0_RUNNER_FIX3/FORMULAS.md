# Recovered cross-branch formula and provenance

## Which branch is included

This is the **calibrated rational-susceptibility q=1,2 branch** recovered from
'Reassess Package Formula' (10 October 2026), combined with the **original
square-loop q=3 formula** from the supplied archive.

It is not silently substituted for the separate odds-interpolation branch
whose anchor was 0.2488113570536495, or the separate common-square-loop variant
whose coefficient was approximately 0.2263373654012468. The complete H(sigma)
polynomial of that odds-interpolation branch was not recovered, so this
package does not invent it or claim to include that branch.

## q=1,2 rational formula

Set sigma = 2d-1, x=1/sigma, lambda=kappa*q, and

    a2 = (8-3q)/2
    a3 = 3(8-3q)/2
    a4 = 3(68-31q+q^2)/2
    a5 = (8664-3798q-11q^2)/12
    a6 = (78768-36714q+405q^2-50q^3)/12.

Then

    F = a2*x^3 + a3*x^4 + a4*x^5
        + (a5+lambda*a2^2)*x^6
        + (a6+2*lambda*a2*a3)*x^7,

    tau = x + F/(1+lambda*F),
    P_cont(d,q) = q*tau/[1+(q-1)*tau].

The exact coefficient is the positive root

    671162525*kappa^2 + 78816735448*kappa - 1133715312500 = 0,

so

    kappa = (sqrt(78816735448^2
                    +4*671162525*1133715312500)-78816735448)
            /(2*671162525)
          = 12.955020155549635614877650672614060076066985372139...

The point of the compensating terms in F is the algebraic expansion

    tau = x+a2*x^3+a3*x^4+a4*x^5+a5*x^6+a6*x^7+O(x^8).

This expansion of the chosen formula does not, by itself, prove those are
coefficients of the exact physical threshold. The coefficients were recovered
from the earlier branch, not independently derived from FK configurations in
this release.

### Calibration is explicit

The anchor input is 0.24881182 = 24881182/100000000. For arbitrary k, direct
rational simplification gives

    P_cont(3,1;k)-0.24881182 =
      -(671162525*k^2+78816735448*k-1133715312500)
       /[50000000*(275*k^2+37928*k+312500)].

Consequently the chosen positive algebraic kappa forces

    P_cont(3,1) = 0.24881182.

This match is **calibration**, not independent validation. The same kappa is
then used in both q=1 and q=2 for every dimension in the table.

## Original q=3 square-loop formula

    r(d) = 2^(1/d)
    vB(d) = 2(r(d)-1)/(2-r(d))
    tB(d) = 2(r(d)-1)/(4-r(d))
    Delta(d) = ((d-1)/2)*log(3/2)*(tB(d)/tB(2))^4
    P_square(d) = vB(d)*exp(Delta(d)) / [1+vB(d)*exp(Delta(d))].

Its definition and old eight-decimal proof sources are preserved byte-for-byte
in `PCD/Q3Defs.lean`, `PCD/Q3BaseBounds.lean`, `PCD/Q3D3.lean` through
`PCD/Q3D11.lean`, and `PCD/Q3Aggregate.lean`.

## Single expression on the supported integer q grid

    chi3(q) = (q-1)(q-2)/2,

    pc_hat(d,q) = [1-chi3(q)] P_cont(d,q) + chi3(q) P_square(d),
    q in {1,2,3}.

Here chi3 is exactly 0,0,1 respectively. This is an integer selector, not a
physical interpolation for noninteger q or q>3. The Lean theorem
`uniformPrediction_eq_fast` records equality with the explicit case split.

**No equality pc_hat=pc_inf is asserted. No physical error bar is attached
to the fast-predictor table. No R,m choice is assigned to that table.**
