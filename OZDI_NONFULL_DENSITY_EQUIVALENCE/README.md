# OZDI_NONFULL_DENSITY_EQUIVALENCE

The Lean source specializes a finite counting argument to the actual odd-zeta jets at positive shifts. It imports the existing `Secondgen.Admission.shiftedJet` from [PAtoms.lean](../secondgen/PreLean/Spine/Admission/PAtoms.lean). The finite pattern is a set of labels. A shift is good when the tuple restricted to that set is algebraically independent over the rationals.

## Statement

For the first $N$ positive shifts let $g$ count good shifts and $M=N-g$. Let $H(N,b,D)$ count ordered samples of $b$ shifts with replacement on which a single nonzero rational polynomial of total degree at most $D$ vanishes at every sampled shift. Each sample may have its own polynomial.

[The main theorem](OZDI_NONFULL_DENSITY_EQUIVALENCE/main.lean) equates the following two assertions for each fixed pattern.

* Some positive integer $c$ satisfies $N\le c g$ for every sufficiently large $N$.
* Some positive integer $b$ satisfies $2H(N,b,D)\le N^b$ for arbitrarily large degrees $D$ at each sufficiently large $N$.

The second condition uses one sample size for the whole tail. The degree quantifier follows the choice of prefix. Both conditions remain open for general odd-zeta patterns.

## Argument and source map

1. [Relations.lean](OZDI_NONFULL_DENSITY_EQUIVALENCE/Spine/Relations.lean) multiplies one relation per dependent shift. The resulting polynomial is nonzero and vanishes on exactly the dependent sites of the prefix. Its degree $D_0$ may depend on the entire prefix.
2. [Samples.lean](OZDI_NONFULL_DENSITY_EQUIVALENCE/Spine/Samples.lean) identifies the samples with functions into the dependent sites as soon as $D\ge D_0$. Thus $H(N,b,D)=M^b$ at every such degree, simultaneously for all $b$. At smaller degrees $H(N,b,D)\le M^b$.
3. [Bounds.lean](OZDI_NONFULL_DENSITY_EQUIVALENCE/Spine/Bounds.lean) proves by induction that
   $$
   N^b N\le M^b N+b g N^b,\qquad
   M^b(N+b g)\le N^b N .
   $$
   Therefore for positive $N$,
   $$
   N\le b g\ \Longrightarrow\ 2M^b\le N^b\ \Longrightarrow\ N\le 2 b g .
   $$
4. [main.lean](OZDI_NONFULL_DENSITY_EQUIVALENCE/main.lean) gives the equivalence and the separate conditional bound for $b=\lceil\sqrt N\rceil$ at positive $N$. The latter gives $b\le 2g+1$ under the stated half-count premise.

## Scope

The equivalence uses no conjectural arithmetic input. The conditional bounds leave the inequality on sample counts as an explicit hypothesis. The [fixed-family package](../OZDI_asym/README.md) supplies a different result with a cutoff depending on the polynomial family. Its native checks cover its own sources.

This package uses the repository's Lean 4.33.0 path dependencies. The scoped module target is `+OZDI_NONFULL_DENSITY_EQUIVALENCE.main:leanArts`.
