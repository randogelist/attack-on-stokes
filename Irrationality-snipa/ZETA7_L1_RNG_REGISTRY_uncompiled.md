# ZETA7 L1 RNG concrete search registry (v1)

Branch: main. B-Tier prepared source and on-paper construction.
Parent: ZETA7_L1_RNG_ARCHITECTURE.txt.
Finite decoder and generator source edge: dc3bc59200fd27b176a0125f8796ee25ac4b7675.
No seed search, Lean execution, empirical approximation or hit is claimed.

## 1. What a finite seed means

The original master implication was universal over a registry. This extension
fixes one explicit registry before search. Raw words are finite bit strings.
A natural n is represented by n true bits followed by one false bit.
Concatenate these tokens to encode a list of naturals. The decoder rejects
unfinished tokens, and its round-trip lemma is prepared in Lean.

Packet version 1:

    [1, generatorLength, rankLength, sigmaNum, sigmaDenMinusOne]
    ++ generatorCode ++ rankRuleCode ++ profileCells

The profile suffix has six naturals per cell, encoding its left endpoint,
right endpoint, and height as numerator/(denominatorMinusOne+1).
Sigma is the exceptional-prime allowance, encoded the same way.
The exact rational shape gate checks nonnegative heights, disjoint cells
inside [0,1/5], total width 1/5, and nonnegative sigma.
The exact score gate checks B(s) < 25493/72000.
The prefilter cannot produce an irrationality result.

The unary encoding is a first transparent total grammar, not an efficient
compressed format. Each encodable finite packet has positive probability
under the previously specified geometric-length/fair-bit sampling law.
No claim of good expected search time or positive hit probability is made.

## 2. Concrete determinant family

Generator code:

    [templates, offset, slope, scaleStride, scaleStart]
    ++ triples (prime, offset, slope)

For K>=1 use the integer-only cutoff

    P_K = {p prime : p>11, p^2 <= floor(log_2 K)}
    q_K = product P_K.

This is a binary-log variant of the earlier natural-log selector. The
existing analytic constant is not automatically transferred to this new
family. The analytic certificate must concern exactly the generated object.

If templates is positive, m_K=templates. If templates is zero, choose

    m_K = max(1, floor(sqrt(q_K / phi(q_K)))),

where the inner quotient is integer division. For each template i<m_K
choose r_i=floor(6q_K/m_K)+1 if i<(6q_K mod m_K), otherwise
r_i=floor(6q_K/m_K). Then sum r_i=6q_K by division with remainder.
The template residue at p is offset+slope*i modulo p, using the first
matching explicit prime override when present. This permits finite
independent per-prime controls and a default rule for all later primes.

For each i, take numerator roots 1<=a<=floor(3K/40) satisfying
a mod p=residue(i,p) at every filter prime p. The numerator is the product
of (t+a^2)^r_i over these roots and all templates. Repeated residue templates
simply add multiplicities; their weights are not silently discarded.

Take poles floor(3K/40)<j<=K with:
- some filter prime divides j;
- for every template i, some filter prime divides j-a for every root a
  of that template, and some (possibly different) filter prime divides j+a.

The implementation tests j mod p=residue and (j+residue) mod p=0
directly, without computing a CRT inverse. Distinct poles are enumerated
by the increasing embedding of a finite subset of range K, then adding 1.
Thus positivity, injectivity, and dimension <=K follow by construction.
Empty initial pole lists are allowed. No raw determinant positivity claim
is inferred from that finite geometry alone.

The cofinal scale set is K=(scaleStride+1)n+scaleStart+1, n>=0.
It is provably cofinal since K>=n. This is a deliberately restricted
v1 search language; no completeness for all possible good families is
asserted. Dyadic and other provably cofinal rules can be added later.

## 3. Local rank budget grammar

A rule has nine naturals:

    [tag, depthConst, depthSlope, depthDivMinusOne, depthPrimePower,
          rankConst, rankSlope, rankDivMinusOne, rankPrimePower].

Tag zero is the exceptional bucket; tag i+1 is profile cell i.
Reject tags beyond the number of cells. Each four-number expression
represents

    a + ceil(b K / ((d+1) max(p,1)^e)).

At a given (K,p), sum the products depth*rank of all matching rules.
This is a finite integer upper-bound candidate, not an asserted matrix
factorization. In particular a zero proposed budget is not automatically
valid.

For v1 every filter prime, p<=7, and p<=K/[q_K(log_2 K+1)^2] is exceptional.
All other small-support primes go to the first containing regular cell
if there is one, otherwise to the exceptional bucket. The prepared routing
lemma proves that any regular assignment lies in its actual interval.
The exact existing prime partition charges the exceptional cost in full.

## 4. Six remaining proof obligations

The registry derives profile validity, exceptional nonnegativity,
cofinal scales, actual pole admissibility and correct regular routing.
A proof-bearing packet must still supply:

1. Matrix bound for the actual canonical denominator exponent at every
   small-support prime on the generated scales.
2. Eventual domination of each regular rank budget by K*cellHeight.
3. Fixed rational-window prime mass upper bound with arbitrary slack.
   This is an ordinary PNT interface, not a moving-modulus conjecture.
4. Eventual exceptional-prime cost <=K^2*(sigma+epsilon).
5. Raw actual determinant positivity at Re(riemannZeta 7).
6. Arbitrary-slack analytic and large-prime decay for exactly this family.

The exact same seed/family binding is maintained throughout. A proof
checker must supply these actual proofs. The structure is not an executable
decision procedure for them and no evidence that such a packet exists
is supplied. The search may remain UNDETERMINED forever.

## 5. Fixed endpoint

    Zeta7Spine.L1RNG.ConcreteRegistry.ZETA7_L1_RNG_CONCRETE_IMPLICATION

For the fixed parser and registry, an admissible encoded seed, the six
checked proof obligations and a negative rational score imply
Irrational (riemannZeta (7 : Complex)).re via the existing master receiver.

The new opt-in source target is +Zeta7L1RNGRegistry_uncompiled:leanArts.
The earlier immutable request zeta7-l1rng-master-004126ef-e01-r1
remains bound only to its original source and target. No new request
is submitted in this source-only batch, and no existing status is polled.

All additions remain _uncompiled. No project goal or provider-pin change.
