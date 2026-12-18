# Character-space geometry and the differential-ideal test

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: structural reduction; no OZDI closure claimed.  
CX_01: excluded.

## 1. The evaluation point as a character

Let R=Q[X_(k,m) : k,m>=0] be the polynomial algebra and let
a_(k,m) be the Dirichlet-convolution generators. FDSN_ARITHMETICS
establishes that the substitution map

  ι : R -> A_FDSN,
  X_(k,m) |-> a_(k,m)

is injective.

The numerical evaluation character is

  ev₀ : R -> R,
  X_(k,m) |-> ζ^(m)(2*k+3).

It factors as χ₀∘ι. OZDI is exactly injectivity of ev₀.

Geometrically, ev₀ is a point of the character space of R, and OZDI
asserts that this point has no nonzero polynomial relation over Q among
its coordinates.

The FDSN theorem proves that the abstract generators a_(k,m) have no
polynomial relation before applying the character. It does not show
that this particular character point is generic.

## 2. The orbit vector field

Define the polynomial derivation

  δ(X_(k,m)) = X_(k,m+1).

It is locally finite on every polynomial: if P involves finitely many
variables, δP also involves finitely many variables.

The character orbit ev_t is

  ev_t(X_(k,m)) = ζ^(m)(2*k+3+t).

For each fixed polynomial P,

  G_P(t)=ev_t(P)

satisfies

  G'_P(t)=ev_t(δP),
  G_P^(r)(0)=ev₀(δ^r P).

This is an exact chain-rule identity, justified by local uniform
convergence of the finite collection of zeta Dirichlet series in
Re(t)>-2.

At t=0, the orbit's velocity is the tangent functional

  λ(P)=ev₀(δP).

It obeys the derivation rule relative to ev₀:

  λ(PQ)=λ(P)ev₀(Q)+ev₀(P)λ(Q).

Thus λ is a tangent vector at the evaluation character.

## 3. What would make the kernel differential?

Let I=ker(ev₀). If δ(I)⊆I, then every P∈I satisfies
δ^rP∈I for every r, and hence

  G_P^(r)(0)=ev₀(δ^rP)=0

for all r>=0. Analyticity would then imply G_P≡0. Germ algebraic
independence would force P=0, proving OZDI.

So δ-stability of I is a sufficient condition for the desired
evaluation faithfulness.

But δ-stability is not automatic. It is equivalent to

  λ(P)=0 for every P∈I.

A polynomial vanishing at a point need not have zero derivative along a
given vector field. In ordinary affine geometry, the ideal of a point
is not invariant under a vector field that moves the point. Here the
orbit has nonzero coordinate velocity:

  λ(X_(k,m))=ζ^(m+1)(2*k+3),

which is not zero (its sign-normalized value is strictly positive).

This does not prove that I is nonzero or nonzero-stable. It shows that
the required differential-ideal property is a new, strong arithmetic
assertion and cannot be inferred from the definition of δ.

## 4. Prime derivations do not supply the missing stability

The prime derivations D_p on the convolution algebra fail to descend
through χ₀, as shown by δ_p-δ_1. Therefore their existence does not
imply δ(I)⊆I.

The commutator

  [A,D_p]=(log p)D_p

and the identity

  A=-sum_p (log p)E_p

describe covariance in the source algebra. They do not prove that the
evaluation kernel is invariant under A or δ.

In particular, one must not infer

  ev₀(P)=0 => ev₀(δP)=0.

That is exactly the missing tangent-ideal statement.

## 5. A useful dichotomy for any hypothetical relation

Suppose P is a nonzero polynomial with ev₀(P)=0. Then exactly one
of the following holds:

A. **Transverse zero:** ev₀(δP) != 0. Then G_P has a simple zero at
   t=0, and the orbit derivative immediately detects the relation's
   transversality. This is compatible with all currently established
   FDSN results and gives no contradiction.

B. **Higher-order contact:** ev₀(δP)=0. One must examine the least r
   with ev₀(δ^rP) != 0. If such r exists, G_P has a zero of finite
   order r. If no such r exists, analyticity gives G_P≡0, contradicting
   germ independence.

Thus the only way the orbit method closes OZDI is to rule out every
finite-order contact of a nonzero rational polynomial with the
evaluation orbit. Germ independence rules out infinite-order contact,
not finite-order contact.

This is a sharper statement of the remaining obstruction.

## 6. Singular endpoint

The exact remaining endpoint can be stated as:

  FDSN_ORBIT_TRANSVERSALITY_EXCLUSION

For every nonzero finite polynomial P over Q,

  ev₀(P) != 0.

Equivalently, no nonzero rational polynomial has even a finite-order
zero along the character orbit at t=0.

This is equivalent to OZDI, so it is not an acceptable unexplained
intermediate lemma. The useful subproblem is to derive a quantitative
arithmetic restriction on the first nonzero orbit derivative at a
hypothetical relation, strong enough to contradict the prime-witness
bounds.

Potential sources to test:
- a uniform lower bound for the first nonzero derivative order;
- a height/denominator bound for rational P combined with orbit derivative
  estimates;
- a prime-coordinate estimate that conflicts with a transverse zero;
- a positivity or total-variation inequality for the coefficient
  sequence of P(a).

None is established here.

## 7. Research conclusion

The orbit Taylor expansion is now fully understood structurally.
The remaining problem is not generic analytic continuation and not
germ independence. It is the arithmetic exclusion of finite-order
intersection between the one-parameter zeta-derivative orbit and every
proper rational algebraic hypersurface.

No CX_01 premise is used. No theorem is promoted. The sole WX remains
numerical evaluation faithfulness.
