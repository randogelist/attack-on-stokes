# Exact FK diagonal identification: proof and formalization boundary

## Definitions

Fix integers d>=2, q>=1. Use finite cubic boxes with wired boundary and the
exact FK weights in PCInf. Put

    theta(p) = inf_{R>=1} W_R(p),
    pc = inf{p in [0,1] : theta(p)>0},
    W_{n+2}(r_n) = 1/(n+2).

The finite FK event probability is continuous and strictly increasing on [0,1],
with endpoint values 0 and 1. Thus r_n is the unique finite root and coincides
with the infimum/quantile definition in PCTheo.

## Subcritical side

For 0<a<pc, the wired FK sharpness theorem supplies c_a>0 with exponential
one-arm decay. The original theorem uses graph-distance balls. A radius-R
l1 ball is contained in the radius-R cube; any path from 0 to the cube boundary
hits the ball boundary, and the induced boundary condition on the ball is
stochastically dominated by fully wired boundary. Thus the wired ball estimate
also bounds the cube one-arm event used here.

Exponential decay implies that for some K_a>0,

    W_R(a) <= K_a/R^2,  R>=2.

For example, from C*exp(-cR) one may take K=4C/c^2: for x>=0,
exp(x/2)>=1+x/2>=x/2, hence exp(x)>=x^2/4. Therefore
C exp(-cR)<=4C/(c^2 R^2).

For n+2>K_a this gives W_{n+2}(a)<1/(n+2), hence a<r_n.
Tests a<=0 are covered by 0<r_n.

## Supercritical side

Monotonicity of W_R in p implies monotonicity of theta. The all-open endpoint
makes the set {theta>0} nonempty. Its infimum definition then yields

    b>pc, b in (0,1)  ==>  theta(b)>0.

Because theta(b)<=W_R(b), for large n,

    1/(n+2) < theta(b) <= W_{n+2}(b),

and therefore r_n<b. Tests b>=1 follow from r_n<1.

## Limit

Apply the two conclusions with a=pc-epsilon and b=pc+epsilon:

    for every epsilon>0, eventually |r_n-pc|<epsilon.

No continuity of theta at pc is assumed; jumps cause no difficulty. The selected
limit pc_theo equals pc_inf by uniqueness of limits.

## What is formalized in the new source

The actual finite lattice definitions; nonnegative FK weights and W; theta<=W;
integer partition polynomials and their real evaluations; quantile/root
identification under finite strict monotonicity; uniqueness of sequence
limits; positivity above the infimum from finite monotonicity; the inverse-
square subcritical squeeze; the supercritical squeeze; and their convergence/
identification consequence are written as Lean proof source.

## What remains to be formalized

The new source is uncompiled. In addition, `FiniteFKFacts` and
`FKSharpnessFacts` are explicit premises without supplied inhabitants. The
finite facts, the FK comparison theory and the deep sharpness theorem must
be formally instantiated for PCInf. The identification of the wired finite-
volume infimum with an independently formalized infinite-volume FK measure
also remains outside this package.

The conditional implication in PCIdentification is NOT an unconditional,
end-to-end Lean proof, and absence of project axiom declarations does not
change that fact.

## Primary mathematical source

H. Duminil-Copin, A. Raoufi and V. Tassion,
*Sharp phase transition for the random-cluster and Potts models via decision
trees*, Annals of Mathematics 189 (2019), 75-99, Theorem 1.2.

https://annals.math.princeton.edu/2019/189-1/p02
https://arxiv.org/abs/1705.03104

The paper's finite wired subcritical estimate was checked in the original
text. The reference supplies non-numerical mathematics, not threshold data.
