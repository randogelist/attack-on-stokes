# ZETA7 L1 RNG — exact symbolic certificate generator (v2)

Branch main; B-Tier construction. Parent: bordered template layer
4fda750d62a0dd83a2d2bd2a6f15ca9772c614ac.
No seed search, native compilation, numerical evaluation or certification.

## 1. Remove the arbitrary characteristic determinant identification

Let G_K(X)=det(X S_K+H_K), with the actual rational slope and intercept
matrices defined in AffineMomentDeterminant. The CRT generator takes every
numerator root a<=floor(3K/40) and every pole j>floor(3K/40).
They are separated; the numerator cannot vanish at -j^2. The existing
LeadingCoefficientBridge therefore gives det S_K != 0, including the
empty matrix convention det=1. This is an exact finite geometry result,
not positivity of G_K at zeta.

Put T_K=S_K^(-1)H_K. Then

    G_K(X)=det(S_K) det(X I+T_K).

The leading coefficient of G_K is det(S_K) by the existing degree theorem.
Hence the normalized polynomial F_K is either det(X I+T_K) or its negative.
For any rational nonsingular B,

    det(X I+B^(-1)T_K B)=det(X I+T_K).

Both signs are handled by the preceding bordered certificate. No
independent determinant-identity assumption is needed.

## 2. Generate exact column depths, not guessed rank terms

For M=X I+B^(-1)T_K B, let d_j be the LCM of the reduced coefficient
denominators of every polynomial entry M_ij in column j. Set

    b_j=v_p(d_j), u_j=d_j/p^b_j.

Thus u_j>0 and v_p(u_j)=0. The polynomial p^b_j M_ij can be cleared
by u_j, so every entry of U=M diag(p^b_j) is integral at p.
The exact depth b_j is the least uniform p-exponent clearing this
column; it is not asserted to be an optimal determinant cost.

Write D=diag(p^b_j), E=D^(-1). Take the bordered certificate
A=0, V=-I, U=M D. Then A-U E V=M. Its proof of p-integrality, its
determinant identity, and its auxiliary depth budget are constructed
from the actual rational polynomial matrix. The preceding Schur/clearing
rule gives

    c_K(p) <= B_gen(K,p;B) = sum_j b_j.

There is no guessed matrix decomposition, omission of harmonic terms,
or evaluation of zeta involved. The bound may overestimate the true
cost substantially. In lattice terms it is a column clearing upper
bound, not the minimum over rational lattices. It is a useful exact
search objective, rather than a proof that a favorable objective exists.

## 3. Finite seed language for the basis

Version 2 extends the bit-word packet by five natural-number tokens
(periodMinusOne, periodicStep, linearStep, linearDivisorMinusOne, flag).
Flag must be 0 or 1. After them comes the entire version-1 packet.
Decode the basis before any sample is accepted.

For pole-coordinate index j define

    e_j=a*(j mod (m+1))+floor(b*j/(d+1)),
    B=diag(p^e_j) if flag=0; diag(p^(-e_j)) if flag=1.

B is always nonsingular for a prime p. The identity occurs with a=b=0.
The recipe is a deliberately small first family; more general
unimodular/transvection or pole-adapted bases can be added later with
separate verified interpreters. No completeness or efficiency of this
basis family is asserted. The existing seed grammar remains unchanged.

The actual output of the symbolic generator is the characteristic
pencil with this basis, its column depths, and the constructed bordered
certificate if a proved bound on their sum is available. The Lean
definition is currently in a noncomputable section, using the existing
matrix inverse and determinant definitions. It is a mathematical
generator specification, not yet a running efficient RNG implementation.

## 4. Refined proof payload

The new proof packet binds the basis recipe to its finite input code.
Instead of supplying arbitrary rank matrices or claiming an unverified
determinant identity, it proves

    for every admitted K and actual small-support prime p,
      B_gen(K,p;decoded basis) <= rankBudget(K,p;decoded rank rules).

This is a universal symbolic obligation. The exact height and exceptional
product templates, normalized analytic factor template, and shared
ordinary theta-PNT attachment are reused. The remaining substantive
estimates still need proofs. A numerical test of any finite number of
scales is insufficient.

The endpoint is

    Zeta7Spine.L1RNG.ConcreteRegistry.SymbolicGenerator.
      ZETA7_L1_RNG_SYMBOLIC_IMPLICATION

and the opt-in source target is +Zeta7L1RNGSymbolic_uncompiled:leanArts.
It requires a checked proof packet for a word and a strict negative
rational score. Existence of such a word is not asserted or sought.
All new sources are uncompiled. The earlier worker-01 request retains
its original immutable source and target. No new request is made.

Static correction in this batch: qualify MomentFamily.zetaValue in
the previous master and analytic modules. This does not alter the
actual zeta target or certify the corrected source.
