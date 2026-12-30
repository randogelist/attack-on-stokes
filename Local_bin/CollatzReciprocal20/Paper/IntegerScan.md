# The remaining count for HistogramBound

This is a paper argument for the input to the candidate Lean reduction.
The counting argument below for multiple hits has not been checked by Lean.

## One fixed quota

Set N = 100014, M = 300N + 140 = 30004340 and K = 4·20^N.
For rank r put d = ⌊9r/10⌋ and D = 3^(r+1). Read d independent pairs of
fair bits. Their counts c_j have weights 1, 2, 1 out of four. Before
pair j, with A_j = ∑_{i<j} c_i, take the centered representative

    b_j ≡ −a · 3^A_j · 4^(d−1−j)  (mod D),    3 ∤ a.

A hit is the event 14 |b_j| ≥ D. Use the same definition at j=d by
inverting 4 in the residue ring when a final auxiliary phase is needed.
The quota is met after M hits. The desired estimate is

    K · #{bit strings with fewer than M hits} ≤ 4^d

uniformly for sufficiently large r and all primitive a.

The prefix phase contains an extra factor 4^d relative to the inverse
powers in Appendix A. This is a unit absorbed in the unrestricted
frequency. The sign of the representative has no effect on a hit.

Bounding each singleton multiplier by 2 cos(π/14) at a hit gives
θ = (1 + cos(π/14))/2 ≤ 99/100 for the conditional average. The sum
of the normalized prefix amplitudes is bounded by θ^M plus the
shortfall probability. The rational comparisons (99/100)^300 ≤ 1/20
and (99/100)^140 ≤ 1/4 make θ^M ≤ 1/K. Thus this one count suffices
for contraction by 1/(2·20^N). A factor 20 in the rank reduction
costs 20^N. The geometric margin absorbs the discarded binomial levels.

## Why one hit is automatic

The centered recurrence is 4 b_{j+1} = 3^c_j b_j + m_j D with |m_j| ≤ 6.
Two adjacent small phases force m_j = 0 since 4+9 < 14. With no hits,
the first d−1 carries vanish. Hence 4^(d−1) divides the nonzero b_0.
For r ≥ 18 we have 4(r+1) ≤ 5d and 3^5 ≤ 4^4, giving D ≤ 4^d.
This contradicts 14 |b_0| < D. It gives a uniform factor 99/100,
which by itself does not yield the required exponent.

## A finite-block proof strategy for the high quota

Fix M and an error tolerance ε, independently of r. On the shortfall
event at most J = 2M+1 carries among the first d are nonzero. Fix a
large integer L, and examine the first J+1 disjoint blocks of L pairs.
For r sufficiently large these end before r/100. Some block has only
zero carries. Union bound over these deterministic blocks. For each
block, let u denote its first pair, and reveal just the history before u.
At this point b_u is nonzero since A_u ≤ 2u < r. Define

    l = ⌊v₂(|b_u|)/2⌋,   v = u + l.

A zero run starting here has length at most l because each step removes
exactly two factors of two. On the event under test l ≥ L. Since
l ≤ log₄ D, v ≤ 0.82r for all sufficiently large r, uniformly in the
history. Thus v plus any fixed number of further pairs is at most d.

If the run first ends after j zero carries with L ≤ j < l, then 4
divides b_{u+j} and hence divides the next nonzero carry. Centering
forces 9 |b_{u+j}| ≥ 2D. Writing S_j = A_{u+j}−A_u gives

    3^S_j ≥ (4/9)·4^j ≥ 4^j/3.

Before any conditioning on a run, S_j is a sum of 2j fair bits. As
3^6 ≤ 4^5, the displayed inequality implies 5(S_j+1) ≥ 6j.
Using (3/2)^6 ≥ (8/5)^5 and E[(3/2)^S_j] = (25/16)^j, the probability
of this early exit is at most (3/2)(125/128)^j. The sum over all j ≥ L
tends to zero with L, regardless of r.

Otherwise the full l steps have zero carries. Write b_* = b_u/4^l,
so v₂(|b_*|) ≤ 1. Put g = ⌈log₂ L⌉ + 3. Reveal all the counts from
u+L through v+g−1, retaining the first L pairs as independent fair
bits. Both v and g were determined before those bits were read.
No conditioning on success of the zero run is used. On success,

    b_v = b_* · 3^(S_L + A_v − A_{u+L}).

Iterating the centered recurrence for g steps from v fixes b_v modulo
4^g once the g carries there are specified, since every power of 3
is invertible modulo 4^g. At most J of the g entries can be nonzero.
There are at most ∑_{j=0}^J binom(g,j) 12^j possibilities. Each one
determines at most one S_L in [0,2L]. Indeed the multiplier b_* loses
at most a single factor of 2, and the order of 3 modulo 2^(2g−1)
is 2^(2g−3) > 2L. This order follows by squaring from v₂(3²−1)=3,
as the other factor at every subsequent squaring has valuation one.

The largest atom of S_L is binom(2L,L)/4^L ≤ 1/√(L+1). This follows by
induction since the ratio of successive central probabilities is
(2L+1)/(2L+2), whose square is at most (L+1)/(L+2). Thus a union bound
over the J+1 candidates gives

    (J+1) · [ (3/2) ∑_{j≥L} (125/128)^j
             + (∑_{j=0}^J binom(g,j) 12^j) / √(L+1) ].

This tends to zero as L grows for each fixed J. Choose L to put the
bound below ε = 1/K, then choose r large enough to fit all the blocks
and tests. This order of choices is uniform in a. It avoids random
starting positions and does not require the full quantitative rate (30).

## Finite version used by WindowCover

There is a shorter counting argument with symbolic integer parameters.
Put J = 2M+1, take L = 4^g and test g+3 carries after reaching v.
Use M disjoint windows of L+1 phase positions, starting at i(L+1).
With fewer than M hits, one window has no hits, so its L internal
carries vanish. For M = 0 the shortfall set is empty. The proof may
include the extra start i = M when taking a maximum. For each fixed g
all the candidate starts are below r/100 for sufficiently large r.

For a fixed start and a fixed prefix, charge an early exit at step j
to all the words with a large count on the next j pairs. Their
normalized mass is at most earlyMass(j), independently of the remaining
bits. On the other branch keep the first L pairs free and fix every
outside bit. The common prefix fixes l and v. The sign of b_* is
fixed and the natural coefficient for S_L is

    b = |b_*| · 3^(A_v − A_{u+L}).

This b is not divisible by four. The next g+3 pair counts are common
to the whole slice. Subtract the signed recurrences of two paths with
equal carry records to see that their incoming values agree modulo
4^(g+3). Hence one decoder on those records gives a residue set S
with at most recordBudget(g+3,J) elements. This slice is contained in
sparseWords(L,g+3,b,S). Its mass, conditional only on the outside
bits, is at most the cardinality of that set divided by 4^L.

Sum the two bounds separately. The early sum can be extended up to
the word length. For the other sum take a maximizing outside history
among the finite slices, with b = 1 and S empty if none occur. Thus a
single n,b,S witnesses the desired inequality for each fixed start.
This last decomposition and averaging are still to be implemented in
Lean. The decoder uses no information about the free bits.

Write C(t,J) for the number of records of length t. A zero head uses
no budget and there are at most twelve nonzero heads. Thus

    C(t+1,J+1) ≤ C(t,J+1) + 12 C(t,J),
    2^t C(t,J) ≤ 24^J 3^t.

The second inequality follows by induction, including C(t,0) = 1.
For any integer A with 27 A 24^J ≤ g+3, the elementary inequality
(g+3)3^g ≤ 3·4^g gives A C(g+3,J) ≤ 2^g = √L. The central atom estimate
therefore bounds the sparse mass by 1/A for A positive. The early
sum is bounded by 64(125/128)^L. Choose A = 2K(J+1), then a common g
large enough for both estimates. The union over the windows costs
at most J+1. The resulting bound is 1/K, uniformly in the frequency.
Neither a polynomial estimate for C nor an effective rank cutoff is
needed. The Lean candidate keeps the zero-budget cases integral.

## From the primitive bound to the histogram

At the second split m=⌊9t/10⌋, the numerator Y = 2^m Z_m is injective
at fixed count. In one residue class modulo D, n distinct nonnegative
numerators have sum at least D·n(n−1)/2. Summing and using
4∑Y = m·4^m gives normalized prefix energy at most 1+m/2 when D≤2^m.
Thus no size cutoff is required. The discarded cases are 100h>51t
or 100(h−i)<3t, where i is the prefix count. On the other slices,
Parseval costs at most m+2 and the index sum at most (t+1)². This leaves
power N−3 = 100011 in (28). Multiplying by the dyadic precision and
using offsetVariation = 2·discrepancy gives HistogramBound.

The Lean files distinguish the high-quota input from its consequences.
Enumeration in CheckScan.mjs checks the identities on finite examples.
