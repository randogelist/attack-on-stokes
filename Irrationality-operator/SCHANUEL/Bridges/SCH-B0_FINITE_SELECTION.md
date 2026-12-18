# SCHANUEL — finite-generation / finite-selection bridge

Target: CLASSICAL_SCHANUEL
Endpoint: SCH-B0
Classification: BX (on-paper derivation complete; Lean verification pending)

## Statement

Let I be a finite index type, let X : I -> C, and let

  K = Q(X_i : i in I).

Then

  trdeg_Q K >= n

if and only if there is a subset J of I with |J| = n such that
(X_j)_{j in J} is algebraically independent over Q.

For classical Schanuel, take I = Fin n x Bool and

  X_(i,false) = z_i,
  X_(i,true)  = exp(z_i).

The hypothesis that z_1,...,z_n are Q-linearly independent belongs to the
universal Schanuel root. It is not needed for this finite-generation bridge.

## Proof: finite selection implies transcendence degree

If J has n elements and the selected observations are algebraically
independent, their values lie in K. Hence K contains an algebraically
independent subset of cardinality n. By the definition of transcendence
degree,

  trdeg_Q K >= n.

## Proof: transcendence degree implies finite selection

Let S = range X. Since I is finite, S is finite. Choose a maximal subset
T of S that is algebraically independent over Q; such a subset exists by
finite maximality.

For every a in S \ T, maximality implies T union {a} is algebraically
dependent. Since T itself is algebraically independent, this means a is
algebraic over Q(T). Thus every generator in S is algebraic over Q(T), and
K = Q(S) is algebraic over Q(T).

Consequently T is a transcendence basis of K over Q and

  |T| = trdeg_Q K.

If trdeg_Q K >= n, choose T' subset T with |T'| = n. For each t in T',
choose an index i_t in I with X_(i_t) = t. Distinct elements t give distinct
indices, and the selected family is algebraically independent because it is
a subfamily of T. This yields the required J.

## Application to classical Schanuel

The observation index type is

  I = Fin n x Bool,

which has cardinality 2n. The generated field is

  K = Q(z_1,...,z_n, exp(z_1),...,exp(z_n)).

Therefore the classical conclusion

  trdeg_Q K >= n

is exactly equivalent to selecting n algebraically independent observations
from the 2n value/exponential observations.

No n+1 bound, all-2n independence, pairwise-independence condition, Ax
theorem, or FDSP2 representation is involved in this bridge.

## Evidence boundary

This finite-generation equivalence is B-Tier closed by the derivation above.
Its Lean implementation and kernel verification remain pending. The
universal finite-selection theorem itself remains the single open WX endpoint.
