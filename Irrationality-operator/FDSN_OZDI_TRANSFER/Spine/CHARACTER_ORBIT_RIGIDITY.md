# Character-orbit rigidity and positivity tests for FDSN_OZDI_TRANSFER

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: new candidate mechanisms and exact obstructions; no closure claimed.  
CX_01: excluded.

## 1. The semigroup of Dirichlet twists

For t >= 0 define

  (T_t f)(n) = n^(-t) f(n).

Then T_t is a multiplicative algebra endomorphism of the Dirichlet
convolution algebra:

  T_t(f*g) = T_t(f) * T_t(g),

because (ab)^(-t)=a^(-t)b^(-t). Also T_0=id and
T_s T_t=T_(s+t).

On the generators,

  T_t(a_(k,m)) = a_(k+t/2,m)

whenever the shifted k-index is allowed; in particular this is an
internal shift of the indexed generator family for t=2r, r a
nonnegative integer.

The evaluation characters satisfy

  χ₀(T_t f)=χ_t(f)=sum_n f(n)n^(-t).

For a polynomial Q in finitely many generators, this gives the orbit
function

  G_Q(t)=χ₀(T_t Q(a)).

For t in a right half-plane this is the corresponding polynomial
expression in shifted zeta derivatives.

## 2. A sufficient orbit-rigidity criterion

Suppose Q(a) is a nonzero element of the generated convolution algebra
and χ₀(Q(a))=0. If one could prove that

  χ₀(T_t Q(a))=0

for every t in a nonempty open interval of real t, then the associated
holomorphic Dirichlet-series function would vanish identically by the
identity theorem. Injectivity of the Dirichlet-series transform would
then give Q(a)=0, contradicting algebraic independence in the
convolution algebra.

Thus the following is a sufficient transfer principle:

  χ₀(Q(a))=0
    => χ₀(T_t Q(a))=0 on an interval.

But this is not a consequence of the semigroup law. A single zero at t=0
does not imply zeros at nearby t. The missing theorem is precisely an
orbit-rigidity property of the special kernel element Q(a). We have not
derived such a property from FDSN_ARITHMETICS.

A weaker finite-order version is insufficient. Knowing that G_Q(0)=0
only says that its Taylor expansion has a positive-order zero; it does
not force G_Q to vanish identically.

## 3. Infinitesimal generator of the twist semigroup

On a suitable weighted ℓ¹ domain, the formal generator is

  (A f)(n) = -(log n) f(n),

so that d/dt T_t f|_(t=0)=A f. It is a derivation for Dirichlet
convolution:

  A(f*g)=A(f)*g+f*A(g),

because log(ab)=log a+log b.

The orbit derivatives are

  G_Q^(r)(0)=χ₀(A^r Q(a))

whenever differentiation under the sum is justified.

This derivation A is distinct from the prime derivations D_p. It is
compatible with the evaluation orbit by construction, but the equation
χ₀(Q)=0 does not imply χ₀(AQ)=0. For example, f=δ_2-δ_1 has
χ₀(f)=0 but χ₀(Af)=-log 2.

Therefore the twist generator does not by itself solve the problem
either. A proof must establish that a hypothetical polynomial relation
forces all relevant orbit derivatives to vanish, not merely the zeroth
one.


## 3a. Prime-derivation covariance under the twist generator

The operators A and D_p satisfy an exact commutator identity. Recall

  (A f)(n)=-(log n)f(n),
  (D_p f)(n)=(1+v_p(n))f(pn).

Then

  (A D_p f)(n)=-(log n)(1+v_p(n))f(pn),

while

  (D_p A f)(n)=-(log(pn))(1+v_p(n))f(pn).

Since log(pn)=log p+log n,

  [A,D_p]f := A(D_p f)-D_p(Af) = (log p)D_p f.

Thus

  **[A,D_p]=(log p)D_p.**

This is the standard weight relation for a dilation generator acting on
prime-coordinate lowering operators. It shows that the compatible
Dirichlet twist has a nontrivial covariance with the FDSN prime derivations.
It does not, by itself, make χ₀(Q)=0 imply χ₀(AQ)=0.

For the twisted characters χ_t(f)=Σ f(n)n^(-t), a direct change of
variable m=pn gives

  χ_t(D_p f)=p^t χ_t(E_p f),

whenever the sums converge absolutely. At t=0 this reduces to the earlier
identity χ₀(D_p f)=χ₀(E_p f). This is a precise compatibility formula
between the prime derivations and the character orbit, not a derivation
on the scalar image.

## 4. Positive-cone partial result

For every k,m,

  (-1)^m ζ^(m)(2k+3)
    = sum_(n>=1) (log n)^m / n^(2k+3) > 0,

where for m=0 the n=1 term is 1, and for m>0 the n>=2 terms are
strictly positive.

Consequently, any nonzero polynomial in the sign-normalized variables
Y_(k,m)=(-1)^m ζ^(m)(2k+3) whose rational coefficients are all
nonnegative has strictly positive value. The same holds with all
coefficients nonpositive, with the sign reversed.

This proves nonvanishing for a restricted coefficient cone. It does not
prove algebraic independence, because a general rational polynomial can
have coefficients of mixed signs and cancellation is possible.

## 5. Why coefficient-sum arguments are insufficient

The coefficient sequence of Q(a) may be nonzero by FDSN algebraic
independence, while its total sum χ₀(Q(a)) is zero. Prime-coordinate
independence detects that the sequence is not identically zero; it does
not control the sum of all its coefficients.

A first nonzero Dirichlet coefficient, a nonzero prime coefficient, or
nonzero germ therefore cannot alone imply nonzero χ₀-value. Any proposed
coefficient invariant must include a proven sign, monotonicity,
dominance, or orbit-rigidity property that survives finite convolution
and polynomial subtraction.

## 6. Refined singular endpoint

The most concrete next candidate is:

  FDSN_CHARACTER_ORBIT_RIGIDITY

For every finite polynomial Q over Q in the generators a_(k,m), if
χ₀(Q(a))=0, prove that χ₀(T_t Q(a)) vanishes on a nonempty open interval,
or establish another independently sufficient mechanism forcing
Q(ζ^(m)(2k+3)) != 0.

This is deliberately not asserted as a theorem. It may be as hard as
OZDI; its value is that it identifies a precise dynamical property of
the evaluation character that would convert the already-established
germ independence into numerical independence.

## 7. Research decision

Continue testing whether FDSN's prime-coordinate structure can control
the T_t orbit of a polynomial relation. In particular:

1. Determine whether the prime derivations and A admit a useful
   commutator identity on the generated algebra.
2. Determine whether the coefficient support of a minimal relation
   imposes a sign or dominance property on Q(a).
3. Test whether a positive linear functional or moment inequality can
   rule out χ₀(Q(a))=0 for the relevant nonzero Q(a).
4. Reject any step that assumes χ₀(Q)=0 implies χ₀(A^r Q)=0.

No endpoint is promoted. The sole WX remains numerical evaluation
faithfulness, now with character-orbit rigidity as a candidate route.
