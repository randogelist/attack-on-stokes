# Single-prime P-functional receiver: formal statement and reduction

Target: FDSN_OZDI_TRANSFER.  
Branch: main.  
Mode: B-Tier.  
Status: on-paper conditional reduction; analytic receiver open.  
Dual Hermite–Biehler: retired.

## 1. Algebraic setup

Let

  J = {(k,m) : k,m∈ℕ},
  x_(k,m) = ζ^(m)(2k+3),

and let P∈ℚ[X_j : j∈J] be a nonzero polynomial. Every P has
finite variable support. Write

  ev(P)=P((x_j)_j),
  a_(k,m)=ev(∂P/∂X_(k,m)).

Assume P is a minimal-degree nonzero relation:

  ev(P)=0,
  P≠0,
  and no nonzero polynomial of smaller total degree vanishes at x.

Then the evaluated gradient is nonzero:

  ∃(k,m), a_(k,m)≠0.

Proof: if all evaluated partial derivatives vanished, choose a
nonzero partial derivative ∂P/∂X_(k,m). It has smaller total degree
than P and evaluates to zero, contradicting minimality. A nonzero
constant cannot be a relation, so P is nonconstant and such a
partial derivative exists.

## 2. Prime-coordinate witness lemma

For r≥2 prime, define

  q_(k,m)(r)=(-log r)^m/r^(2k+3).

**Lemma.** For every finite set F⊂J, the functions
{q_(k,m)|_primes : (k,m)∈F} are linearly independent over ℂ.

**Proof.** Suppose a finite combination vanishes at every prime:

  Σ_(k,m)∈F a_(k,m) q_(k,m)(r)=0.

Choose the least k₀ for which some a_(k₀,m) is nonzero, and let
m₀ be the largest m with a_(k₀,m)≠0. Multiply by r^(2k₀+3).
The terms with k=k₀ form a nonzero polynomial Q(log r) of degree
m₀. All terms with k>k₀ have total magnitude
O((log r)^M/r²) for some finite M. Hence

  Q(log r)=O((log r)^M/r²)

along the unbounded primes. The right side tends to zero, whereas a
nonzero polynomial evaluated at log r cannot tend to zero. Contradiction.

Apply the lemma to the nonzero evaluated gradient. There exists a
prime p such that

  B_P(p):=Σ_(k,m) a_(k,m)q_(k,m)(p) ≠ 0.

## 3. P-functional coefficient and pole

For n≥0 define

  b_P(n)=Σ_(k,m) a_(k,m)
            (-log(n+1))^m/(n+1)^(2k+3).

Then B_P(p)=b_P(p-1), so the detecting prime satisfies

  b_P(p-1)≠0.

Because P has finite support and every exponent 2k+3≥3,

  Σ_(n≥0)|b_P(n)|<∞.

Define the canonical P-functional

  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)²),

on ℂ away from the positive-square poles. Its residue at z=p² is

  Res_(z=p²) H_P(z) = -p² b_P(p-1) ≠ 0.

The residue follows by isolating the n=p-1 summand; the remaining
series is holomorphic near p² by normal convergence on a small
neighborhood avoiding all other squares.

## 4. Exact single-prime boundary limit

For any ℓ¹ sequence b:ℕ₀→ℂ and any p≥1, set

  H(z)=Σ_(n≥0)b(n)/(1-z/(n+1)²).

Then

  lim_(y↓0) y H(p²+i y)= i p² b(p-1).

**Proof.** Isolate n=p-1:

  yH(p²+iy)
    = y b(p-1)/(1-(p²+iy)/p²)
      + y Σ_(n≠p-1) b(n)/(1-(p²+iy)/(n+1)²).

The first term is exactly i p²b(p-1). For n≠p-1, the square-gap
inequality gives

  | y (n+1)² b(n) /
      ((n+1)²-p²-i y) |
    ≤ y (p+1)|b(n)|.

Summing,

  | y Σ_(n≠p-1) b(n)/(1-(p²+iy)/(n+1)²) |
    ≤ y(p+1) Σ_n |b(n)| -> 0.

Therefore the stated limit holds.

## 5. Formal conditional contradiction theorem

For a minimal nonzero relation P, let p be any prime supplied by
Section 2. The following implication is rigorous:

  [H_P(p²+i y)=O_(P,p)(1) as y↓0]
      -> b_P(p-1)=0
      -> contradiction.

Indeed, boundedness implies yH_P(p²+iy)→0, while Section 4
identifies the limit as i p²b_P(p-1)≠0.

Equivalently, the single-prime analytic receiver

  SINGLE_PRIME_BOUNDARY(P,p):
    ∃ C<∞, ε>0, ∀ y∈(0,ε),
      |H_P(p²+i y)|≤C

is incompatible with the minimal relation plus the FDSN witness.

The quantifier needed for a proof is:

  for every minimal nonzero relation P,
  there exists a detecting prime p,
  and SINGLE_PRIME_BOUNDARY(P,p) holds.

It is not necessary to establish boundedness at every square or
constancy of H_P throughout the upper half-plane.

## 6. Dedekind RH interface

The available literature-CX premise is

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

The remaining conditional theorem would have to be:

  RE_DEDEKIND_RH
    -> for every minimal relation P and a detecting prime p,
       SINGLE_PRIME_BOUNDARY(P,p).

This is a P-dependent analytic estimate. It is not a standard
formal consequence of the Dedekind RH statement alone. A proof must
identify an explicit-formula or completed-zeta identity for H_P and
derive the displayed uniform bound as y↓0. Standard prime-counting
error estimates do not automatically provide such a bound.

No such adapter is currently established. The receiver is therefore
a precise open obligation, not a proved implication from RH.

## 7. Active dependency chain

  minimal relation P
    -> nonzero evaluated gradient
    -> prime-coordinate separation
    -> detecting prime p with b_P(p-1)≠0
    -> nonzero residue at p²
    -> [Dedekind RH + proved P-dependent boundary adapter]
    -> boundedness at p²
    -> contradiction
    -> OZDI.

## 8. Evidence and status

The minimal-gradient argument, finite prime separation, ℓ¹
summability, residue formula, and single-prime boundary limit are
derived on paper. The P-functional S00–S04d source is still a
candidate Lean development; FDSN native verification is UNKNOWN
according to PRELEAN_AUDIT.md. No cross-package import or Lean
execution was performed here.

Remaining WX endpoints: 1

## 9. RH suitability reassessment

No RH hypothesis currently has a proved adapter to this receiver.
Classical RH is the natural first source for untwisted von Mangoldt
prime-power estimates. All-field Dedekind RH is the broadest existing
formal CX in the repository and includes the classical Q case; it is
the best umbrella assumption to retain if an explicit-formula adapter
is found. Dirichlet GRH would become more relevant only after a
character or arithmetic-progression decomposition of b_P. Hecke GRH
requires a Hecke-character/prime-ideal decomposition. Automorphic GRH
has no current coefficient system to act on.

**Strength correction:** because
lim_(y↓0)yH_P(p²+iy)=ip²b_P(p-1), local boundedness at p² forces
b_P(p-1)=0. Since FDSN selected p precisely so this coefficient is
nonzero, the proposed boundedness is not a routine RH error estimate;
it already contains the decisive contradiction. Any RH derivation
must prove a genuinely new implication from the hypothetical relation,
without assuming the conclusion. Standard RH/GRH upper bounds do not
supply it.

## 10. Final RH suitability reassessment

The current coefficient family is built only from rational-prime rows
(-log p)^m/p^(2k+3), and its Euler expansion uses the ordinary
von Mangoldt function for ζ_Q. No number-field ideal coefficients,
Dirichlet-character twists, Hecke characters, or automorphic
coefficients occur in the present P-functional.

Accordingly:

1. **Classical RH** is the most directly matched RH hypothesis for an
   initial explicit-formula experiment, because it controls the
   ordinary von Mangoldt sums attached to ζ_Q.
2. **All-field Dedekind RH** is a broader formal CX already present in
   the project, but its extra number-field scope currently has no
   object to act on. It adds no identified estimate for this P-functional
   beyond its K=Q classical-RH consequence.
3. **Dirichlet GRH** becomes relevant only after a genuine decomposition
   of b_P into character twists or arithmetic-progression sums.
4. **Hecke GRH** requires a number-field/Hecke-character decomposition.
5. **Automorphic GRH** has no current automorphic L-function or
   coefficient system in this construction.
6. **Function-field RH** is an analogue, not a direct input for these
   characteristic-zero zeta constants.

**Critical equivalence:** for the fixed detecting prime p, the
off-diagonal part of H_P is locally bounded near p² by ℓ¹
summability and the positive-square gap. Isolating the diagonal term
therefore shows

  H_P(p²+i y)=O(1) as y↓0
    iff b_P(p-1)=0.

But FDSN has selected p precisely so b_P(p-1)≠0. Thus the requested
boundary boundedness is not a routine consequence or auxiliary
estimate: it is exactly the vanishing of the coefficient that the
arithmetic witness says is nonzero. Any implication from an RH
hypothesis plus Relation(P) to this boundedness already proves that
no such P exists, i.e. it is an OZDI-strength theorem.

No standard consequence of classical RH, Dedekind RH, Dirichlet GRH,
or Hecke GRH is known to provide this implication. Their usual
explicit-formula estimates control averaged prime sums or error terms;
they do not imply algebraic noncancellation of arbitrary finite
rational combinations of the values ζ^(m)(2k+3).

**Decision:** do not freeze Dedekind RH as the preferred mathematical
input. Use classical RH only as the best-matched test hypothesis for
the ordinary prime-power expansion. Retain all-field Dedekind RH as
an optional broader CX if a genuine number-field adapter is later
constructed. At present no RH is established as suitable to close
the analytic receiver.

## 11. Multiple RH-type inputs are permitted

The analytic input need not be a single RH. Introduce an explicit
conjectural package, for example

  CX_RH_BUNDLE :=
    RH_classical
    ∧ GRH_Dirichlet
    ∧ RH_Dedekind
    ∧ GRH_Hecke
    ∧ GRH_automorphic
    ∧ CX_zero_density
    ∧ CX_pair_correlation,

where each component is included only with a precise literature
statement and its own formal declaration. This package is a conjunction
of assumptions, not a proof, and overlapping components must be
recorded rather than silently counted as independent strength.

Potential roles:
- Classical RH: ordinary von Mangoldt sums for ζ_Q.
- Dirichlet GRH: character twists and progression sums.
- Dedekind RH: prime-ideal sums in number fields.
- Hecke GRH: Hecke-character prime-ideal sums.
- Automorphic GRH: only if an automorphic coefficient system is
  explicitly introduced into the coefficient transform.
- Zero-density hypotheses: exceptional-zero and averaged zero control.
- Pair-correlation hypotheses: fine-scale zero statistics, not by
  themselves pointwise coefficient noncancellation.

The current b_P is built from rational-prime/log-power rows and has
no character, ideal, Hecke, or automorphic twist. Thus the first
adapter is still the classical ζ_Q explicit formula. Additional RH
components become useful only after an exact decomposition of b_P
into the corresponding twisted/ideal/automorphic sums is proved.

## 12. What the bundle must prove

The exact receiver remains

  CX_RH_BUNDLE ∧ Relation(P)
    -> H_P(p²+i y)=O(1) as y↓0,

for a prime p selected by the nonzero FDSN gradient.

But the boundary identity proves

  H_P(p²+i y)=O(1)  iff  b_P(p-1)=0.

Since FDSN selects p with b_P(p-1)≠0, this implication already
contradicts the assumed relation and establishes OZDI. It is therefore
not a routine consequence of better prime-counting error terms. The
bundle must yield a new arithmetic identity or noncancellation theorem
from Relation(P), not merely sharper upper bounds for prime sums.

The appropriate intermediate research target is:

  RH_BUNDLE_TO_GRADIENT_IDENTITY:
    CX_RH_BUNDLE ∧ Relation(P)
      -> an independently derived identity forcing the
         FDSN-detecting prime coefficient b_P(p-1) to vanish.

The proof must show the identity arises from explicit formulas,
functional equations, character orthogonality, or a zero-statistical
formula with all transforms and error terms justified. It must not
assume coefficientwise vanishing, boundary boundedness, or functional
annihilation as a premise.

Thus multiple RH inputs are allowed and may be more useful than one,
but no combination currently has a demonstrated adapter to this
gradient identity. This is the single remaining WX.

## 13. Combined RH route: completed-zeta transform and character resolution

For the fixed gradient coefficients a_(k,m), define

  G_P(s)=Σ_(k,m) a_(k,m) ζ^(m)(2k+3+s)
       =Σ_(n≥1)b_P(n)n^(-s).

For |z|<1, absolute convergence and the geometric expansion give

  H_P(z)=Σ_(r≥0)G_P(2r)z^r.

Indeed,
  1/(1-z/n²)=Σ_(r≥0)z^r n^(-2r),
and the double sum is absolutely convergent since b_P∈ℓ¹ and
|z|<1. This is an exact bridge from the P-functional to the even
shift sequence of the Dirichlet transform.

### 13A. Completed Riemann xi route

Let
  ξ(s)=1/2 s(s-1)π^(-s/2)Γ(s/2)ζ(s),
so ξ is entire and ξ(s)=ξ(1-s). For each generator argument
w=2k+3+2r, the functional equation reflects w to 1-w, a negative
even integer. Differentiating the identity expresses ζ^(m)(w) as a
finite linear combination of derivatives of ξ and the known gamma/
elementary prefactors at 1-w.

Under classical RH, the nontrivial zeros of ξ have real part 1/2.
The Hadamard product therefore gives explicit zero-sum expressions
for logarithmic derivatives of ξ at the reflected negative-even
points. These expressions can be used to seek estimates or positivity
relations for the sequence G_P(2r).

Important: the functional equation and Hadamard product are
unconditional; RH supplies the zero-line location. The zero-sum
representation alone does not force G_P(2r)=0 or b_P(p-1)=0.
A new relation-specific identity is still required.

### 13B. Dirichlet-character resolution

For a modulus q and (a,q)=1, character orthogonality gives

  1_(n≡a mod q)
    =1/φ(q) Σ_(χ mod q) conjugate(χ(a))χ(n).

Thus prime sums built from q_(k,m)(p) can be decomposed into
Dirichlet-character sums. GRH for Dirichlet L-functions can then
control the corresponding progression sums and their truncation
errors.

But this decomposition is an averaging identity. It does not by
itself turn a nonzero individual coefficient b_P(p-1) into zero.
To obtain a useful new constraint, the hypothetical polynomial
relation must yield a family of compatible identities across moduli
and residue classes, not merely the original single scalar equation.

### 13C. Dedekind and Hecke extension

If the coefficient construction is extended from rational primes to
prime ideals of a number field K, the corresponding logarithmic
derivatives of ζ_K and Hecke L-functions become natural inputs.
Dedekind RH and Hecke GRH can then control those prime-ideal sums.

This requires an explicit number-field lift of the q_(k,m) rows and
a trace/norm or Euler-factor identity connecting the lifted functional
back to the original rational-prime coefficient b_P. No such lift
has yet been established. Without it, the extra RH assumptions are
unused hypotheses.

### 13D. What the combined package must deliver

The viable combined target is not a direct pointwise RH estimate.
It is a relation-to-moment identity:

  CX_RH_BUNDLE ∧ P(ζ-jet)=0
    -> a proved identity among {G_P(2r)}_(r≥0)
    -> a coefficient identity for b_P
    -> b_P(p-1)=0 at the FDSN-detecting prime.

The last conclusion contradicts the prime-witness lemma.

A valid derivation must specify:
1. the exact completed zeta/L-functions used;
2. the functional-equation transformations and differentiated
   gamma factors;
3. the zero sums or explicit formulas and convergence/regularization;
4. the character or prime-ideal orthogonality step, if used;
5. the precise identity linking the hypothetical relation to the
   P-dependent sequence G_P(2r);
6. why that identity forces the selected coefficient to vanish.

No such relation-to-moment identity is currently known from the
available sources. Multiple RH inputs are permitted, but their
combination does not automatically provide it.
