# No finite-dimensional shift closure in the free polynomial algebra

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier structural lemma.  
Status: on-paper proof.  
CX_01: excluded.

## 1. Polynomial shift derivation

Let

  R = Q[X_(k,m) : k,m >= 0]

and define the derivation δ by

  δ(X_(k,m)) = X_(k,m+1).

Every P in R depends on finitely many variables. If P is nonconstant,
let

  M = max{m : P depends on some X_(k,m)}.

Choose k₀ such that ∂P/∂X_(k₀,M) != 0.

## 2. Leading shifted-variable lemma

For every r >= 0, the polynomial δ^r(P) contains the variable
X_(k₀,M+r) with coefficient

  ∂P/∂X_(k₀,M),

when viewed as a polynomial in X_(k₀,M+r), and no other term can
contribute to that top variable.

More precisely,

  ∂(δ^r P)/∂X_(k₀,M+r)
    = ∂P/∂X_(k₀,M).

Reason: in r applications of δ, the only way to produce a variable
whose second index is M+r is to apply all r shifts to one occurrence
of X_(k₀,M). If the shifts are split among two or more factors, each
resulting second index is at most M+r-1. If the original variable had
second index below M, even applying all r shifts gives an index below
M+r. The Leibniz rule counts the possible occurrence of
X_(k₀,M) exactly as the formal partial derivative of P.

Since ∂P/∂X_(k₀,M) is nonzero, δ^rP genuinely depends on
X_(k₀,M+r).

## 3. Linear independence of the shift orbit

The polynomials

  P, δP, δ²P, δ³P, ...

are linearly independent over Q.

Proof: suppose a finite relation exists,

  sum_(r=0)^R q_r δ^rP = 0,

with q_R != 0. The term δ^R P depends on
X_(k₀,M+R), while every δ^rP with r<R depends only on variables
whose second index is at most M+r < M+R. Thus the coefficient of
the top variable X_(k₀,M+R) in the sum is q_R times the nonzero
polynomial ∂P/∂X_(k₀,M), which cannot vanish. Contradiction.

Therefore the Q-span of the shift orbit of any nonconstant P is
infinite-dimensional.

## 4. Consequence for the proposed finite-module route

There is no finite-dimensional Q-vector subspace W of R which:
- contains a nonconstant P; and
- is invariant under δ.

Indeed, invariance would put every δ^rP in W, contradicting their
linear independence.

Thus a finite-dimensional shift-invariant module cannot be constructed
inside the free polynomial algebra R for a nonconstant relation.

This rules out one proposed route to propagation at the source-algebra
level.

## 5. What remains possible

The result does not rule out:

1. A finite-dimensional recurrence after applying the numerical
   evaluation ev₀. Such a recurrence would be a new arithmetic theorem
   about the evaluated sequence c_r(P)=ev₀(δ^rP).
2. A finite-dimensional module in a quotient R/J where J is an
   independently established ideal. Taking J=ker(ev₀) would make
   δ-invariance exactly the desired propagation and is therefore
   circular unless established by another argument.
3. An infinite-dimensional but Noetherian differential-module argument
   with a quantitative uniqueness theorem.
4. A direct estimate proving ev₀(P) != 0 without propagation.

In particular, no recurrence for c_r(P) follows from the formal
linear-independence result. Evaluation can create linear relations that
do not exist in R.

## 6. Consequence for FDSN_OZDI_TRANSFER

The finite-dimensional shift-closure proposal is impossible in the
unquotiented polynomial algebra. The search should move to a genuinely
arithmetic recurrence after evaluation, or to a different character
nonvanishing mechanism.

This is a structural obstruction, not a counterexample to OZDI. It
does not close the sole WX: numerical evaluation faithfulness.
