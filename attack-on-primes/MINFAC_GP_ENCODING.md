# MINFAC GP ENCODING

Branch: `main`  
Target: B-Tier exact arithmetic identity  
Package: `attack-on-primes`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

## 1. Exact diagonal

For an integer `N`, define the nontrivial-divisor predicate

\[
\operatorname{Hit}_N(q)
\;:\Longleftrightarrow\;
2\le q\ \wedge\ q\mid N.
\]

Its real GP diagonal is

\[
D_N(q)=
\begin{cases}
1,&\operatorname{Hit}_N(q),\\
0,&\text{otherwise}.
\end{cases}
\]

Define the first-hit statement

\[
\operatorname{FirstHit}_N(q)
\;:\Longleftrightarrow\;
D_N(q)=1
\quad\wedge\quad
\forall m<q,\ D_N(m)=0.
\]

For every `N ≠ 1`, the exact reversible encoding is

\[
\boxed{
q=\operatorname{minFac}(N)
\iff
\operatorname{FirstHit}_N(q).
}
\]

The forward direction uses that `minFac N` is prime and divides `N`. The
reverse direction uses the universal minimality theorem
`Nat.minFac_le_of_dvd` and the zero diagonal at all preceding coordinates.

## 2. Mersenne specialization

The prime package defines

\[
\operatorname{primeStep}(p)
=
\operatorname{minFac}(2^p-1).
\]

For `1 < p`, the generic theorem specializes to

\[
\boxed{
q=\operatorname{primeStep}(p)
\iff
\operatorname{FirstHit}_{2^p-1}(q).
}
\]

For the fixed symbolic record seed

\[
P=2^{136279841}-1,
\qquad
Q=\operatorname{minFac}(2^P-1),
\]

this gives

\[
\boxed{
q=Q
\iff
D_{2^P-1}(q)=1
\ \wedge\
\forall m<q,\ D_{2^P-1}(m)=0.
}
\]

This fixed specialization uses only `1 < P`. It does not use the package axiom
`RECORD_SEED_IS_PRIME`.

## 3. Lean declarations

Source: [`MinFacGP.lean`](MinFacGP.lean)

- `PrimeSeedAdmissibility.MinFacGP.DivisorHit`
- `PrimeSeedAdmissibility.MinFacGP.gpDiagonal`
- `PrimeSeedAdmissibility.MinFacGP.FirstHit`
- `PrimeSeedAdmissibility.MinFacGP.MINFAC_EQ_IFF_GP_FIRST_HIT`
- `PrimeSeedAdmissibility.MinFacGP.PRIME_STEP_EQ_IFF_GP_FIRST_HIT`
- `PrimeSeedAdmissibility.MinFacGP.RECORD_SUCCESSOR_EQ_IFF_GP_FIRST_HIT`
- `PrimeSeedAdmissibility.MinFacGP.RECORD_SUCCESSOR_GP_FIRST_HIT`
- `PrimeSeedAdmissibility.MinFacGP.RECORD_SUCCESSOR_GP_READOUT`

Static audit surface: [`MinFacGPWorkCheck.lean`](MinFacGPWorkCheck.lean)

## 4. What has and has not been encoded

This layer is exact:

\[
\texttt{minFac}
\longleftrightarrow
\texttt{first nonzero GP diagonal coordinate}.
\]

It is not yet a complexity reduction. Evaluating the diagonal at `q` still
requires deciding `q ∣ N`. No dyadic coordinate compression, shift operator,
nilpotency theorem, resolvent identity, or analytic GP bridge is claimed in
this first layer.

## 5. Reserved next layers

The exact diagonal supports three later refinements, kept separate so that no
stronger statement is silently imported:

1. **Admissible-progression restriction.** For prime `p ≥ 3`, restrict the
   search to `q = 2 p m + 1`.
2. **Dyadic chart.** Write `m = 2^k + t`, with `0 ≤ t < 2^k`, so the shell
   boundary is `(k,2^k-1) -> (k+1,0)`.
3. **Operator layer.** Define the killed successor on the exact diagonal and
   prove the first-hit index equals its nilpotency index; only then introduce
   a finite resolvent polynomial.

Those refinements should be added as independent declarations after this base
module receives a matching native work check.

## 6. Evidence boundary

The files are prepared source on `main`. No local Lean, Lake, or kernel command
was run. No native worker was assigned for this target, so compilation,
theorem-level axiom output, and a native work pass remain unobserved. Prepared
source is not final certification, database admission, or publication of a
numerically evaluated prime.
