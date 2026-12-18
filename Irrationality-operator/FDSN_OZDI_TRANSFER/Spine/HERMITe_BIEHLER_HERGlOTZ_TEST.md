# Hermite–Biehler and Herglotz test for the OZDI P-functional

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: exact criterion and sign obstruction.  
Permitted CX inputs: only independently established literature hypotheses;
no custom boundary-admission axiom equivalent to OZDI.

## 1. Canonical entire denominator

The P-functional is

  H_P(z)=Σ_(n>=0) b_P(n)/(1-z/(n+1)^2).

Let

  S(z)=sin(π√z)/(π√z)
      = product_(N>=1) (1-z/N²).

This is an entire function, independent of the branch of √z, with simple
zeros exactly at the positive integer squares. Its derivative at a
positive square is nonzero. Therefore

  T_P(z)=S(z)H_P(z)

extends to an entire function whenever b_P is ℓ¹. Both S and T_P are
real entire when the coefficients b_P(n) are real.

The meromorphic quotient is

  H_P=T_P/S.

The residue identity gives

  Res_(z=N²) H_P(z)=-N² b_P(N-1),

and equivalently

  T_P(N²) = S'(N²)(-N² b_P(N-1)).

Thus the coefficient sequence is encoded by the values of the entire
function T_P at the zero set of S.

## 2. Herglotz–Nevanlinna criterion

For Im(z)>0,

  Im(1/(1-z/N²)) > 0.

If every b_P(n) is real and nonnegative, then H_P maps the upper
half-plane into itself and is a Herglotz–Nevanlinna function. Its
positive-square poles have residues -N²b_P(N-1)≤0, exactly as required
by the Herglotz representation.

Conversely, if H_P is Herglotz, every real pole residue must be
nonpositive. Hence b_P(n)≥0 for every n. Therefore, under the stated
ℓ¹ and realness assumptions,

  H_P is Herglotz  <=>  b_P(n) >= 0 for all n.

The corresponding anti-Herglotz criterion is b_P(n)≤0 for all n.

This is an exact characterization, not merely a sufficient estimate.

## 3. Why the criterion does not cover a general minimal relation

The evaluated gradient coefficients are

  a_i=(∂_i P)(ζ-jet values),

and

  b_P = Σ_i a_i a_i^arith.

Although the zeta derivative values are real, the rational polynomial
partial derivatives a_i can have mixed signs. The arithmetic functions
a_i^arith also have the factor (-log n)^m, so their signs depend on m.
Finite Dirichlet convolutions in P introduce further sign changes.

There is no established reason that b_P is coefficientwise
nonnegative or nonpositive for an arbitrary minimal relation.

Multiplying P by -1 changes every b_P(n) to its negative but cannot
remove mixed signs. Multiplying by a positive scalar likewise does
not fix them.

Thus the Herglotz theorem is available as a literature theorem only
for a restricted sign cone of coefficient sequences. It cannot
currently be applied to every hypothetical relation.

## 4. Hermite–Biehler formulation

Since S and T_P are real entire, form

  E_P(z)=S(z)+iT_P(z).

The classical Hermite–Biehler theorem applies if E_P is a
Hermite–Biehler entire function: in one standard formulation, E_P
has no real zeros and satisfies

  |E_P(z)| > |E_P(bar z)|   for Im(z)>0,

with the appropriate convention for the upper/lower half-plane.
Equivalent formulations require the real and imaginary parts S,T_P
to have simple, real, interlacing zeros and the correct Wronskian
orientation.

If this property holds, the quotient T_P/S is a Nevanlinna function
(up to the sign convention). In particular, its poles are real and
their residues have one sign. This again forces the b_P(n) to have
one sign.

The Hermite–Biehler theorem is unconditional, but its hypotheses are
not automatic from S being a canonical product and T_P being real
entire. The zero interlacing or upper-half-plane inequality must be
proved for each P. No such proof is presently available.

## 5. Relation to the old dual weak-HB construction

The historical construction considered

  E_±(z)=S(z)(1 ± i H_P(z)) = S(z) ± iT_P(z).

If both E_+ and E_- satisfy the appropriate weak Hermite–Biehler
reflection inequalities and S,T_P are real entire, reflection
interchanges E_+ and E_-. The two inequalities then force equality
of their moduli in the upper half-plane:

  |S+iT_P|=|S-iT_P|.

Away from zeros of S this is equivalent to Im(H_P)=0. Since H_P is
holomorphic on the upper half-plane, it must be constant there.
Its nonzero square-pole residues then vanish, forcing b_P=0.

This is a valid conditional receiver mechanism. The unresolved
obligation is to establish both weak-HB inequalities from an
independent, literature-grounded CX input. The inequalities themselves
must not be assumed as an unnamed substitute for OZDI.

## 6. Literature-CX screening

Potential unconditional theorems:
- Herglotz–Nevanlinna representation;
- Hermite–Biehler theorem;
- de Branges theory for Hermite–Biehler functions.

These may be invoked only after their hypotheses are established for
S and T_P or E_±.

Potential conjectural inputs from established literature:
- RH / Dedekind RH;
- GRH for suitable number fields or characters.

These control zeros of zeta/L-functions and prime-counting errors.
They do not automatically imply the required zero interlacing of
S,T_P, or the two weak-HB inequalities for E_±. An explicit theorem
connecting the relevant L-function zero hypothesis to this specific
P-dependent entire pair is required.

A hypothesis asserting the two weak-HB inequalities for every
hypothetical relation would be essentially the missing OZDI admission
and is not an acceptable independent CX input.

## 7. Best next test

For a fixed finite polynomial P, calculate or derive the sign pattern
of b_P(n). There are three cases:

1. b_P(n)≥0 for all n and some coefficient is nonzero: H_P is
   Herglotz and has a genuine positive-square pole. This is compatible
   with Herglotz theory; it does not yield boundedness.
2. b_P(n)≤0 for all n and some coefficient is nonzero: the
   anti-Herglotz analogue applies.
3. b_P has mixed signs: neither Herglotz nor anti-Herglotz applies
   directly; investigate a structured decomposition into positive
   measures or a P-dependent multiplier that preserves the relation
   and yields a one-sign spectral measure.

The third case is the general case and remains unresolved. A
P-dependent multiplier is acceptable only if its construction is
independent of the desired conclusion and preserves the exact
coefficient-recovery implication.

## 8. Conclusion

The P-functional admits an exact real-entire/Herglotz/Hermite–Biehler
framework. This makes the analytic receiver much more concrete.

However, the standard literature theorems do not supply their own
hypotheses. The sign condition or Hermite–Biehler zero geometry must
come from an additional property of the FDSN gradient coefficients,
or from a precisely identified literature CX with a proved adapter.

No Dedekind RH implication, no OZDI closure, and no evidence promotion
is claimed.
