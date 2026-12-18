# AHVRPNT source audit for secondgen

**Target:** APERY_AHVR_GRAM_PFA  
**Inspected source root:** `LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src`  
**Status:** source-level interface audit; no secondgen import or build.

## 1. Actual public endpoint

The package root `AHVRPNT.lean` proves
[
 \texttt{zeroCountingMeasure\_from\_primePowers}
]
under an explicit provider
`ArithmeticHilbertVectorResolvent`. It concludes weak convergence of
smoothed prime statistics to the zero-counting statistic for a primitive
Dirichlet character.

This is not, as currently stated, a representation theorem for the GP
arithmetic measure
[
 \mu_{GP}=\sum_{N\geq1}N^{-3}\delta_{(N^{-2},\log N)}.
]

## 2. Prime-power moment interface

`AHVRPrimeMoments.lean` defines
[
 \operatorname{primePowerMoment}(\chi,k,s)
 =\sum_{n\geq0}
   \operatorname{LSeries.term}
   (n\mapsto \chi(n)\Lambda(n)(\log n)^k)(s).
]
It proves absolute convergence for (\operatorname{Re}s>1), identifies
derivatives of the Euler germ with explicit correction derivatives minus
prime-power moments, and reconstructs the character zero-counting measure
through Taylor response.

The underlying arithmetic coefficients are supported on prime powers and
weighted by (chi(n)\Lambda(n)). They are not the all-integer GP weights
(N^{-3}).

## 3. Spectral interface

`AHVRPrimeSpectral.lean` defines the Poisson kernel
[
 K_a(t,c)=\frac{a}{(t-c)^2+a^2}
]
and proves weak convergence
[
 \frac1\pi\int f(t)
   \sum_{\gamma\in\Gamma}
   \frac{a}{(t-\gamma)^2+a^2}\,dt
 \longrightarrow
 \sum_{\gamma\in\Gamma}f(\gamma),
]
under the stated weighted summability of the ordinate family and compact
support/continuity assumptions on (f).

This is a positive spectral measure limit on the zero-ordinate line. It is
not the GP two-variable moment measure on ([0,1]\times[0,\infty)).

## 4. Corrected secondgen bridge

The previously proposed direct identity
[
 \text{GP Gram} = \text{AHVRPNT Poisson Gram}
]
is not supported by the current AHVRPNT declarations. The two sides have
different underlying spaces and different coefficient measures.

A valid bridge must first construct an explicit map, for example a
test-function transform
[
 \mathcal T:
 \operatorname{span}\{(t,x)\mapsto t^k(-x)^m\}
 \longrightarrow C_c(\mathbb R),
]
or a more suitable smooth/Schwartz test space, and prove that the GP
mixed-moment functional agrees with the AHVRPNT zero-statistic functional
after applying (mathcal T). No such map is currently identified.

Alternatively, the GP measure may be retained as a separate arithmetic
moment representation, with AHVRPNT entering only later as an independent
spectral invariant. That architecture requires no false direct measure
identification.

## 5. Revised design decision

For secondgen, keep these as distinct objects:

1. (mu_{GP}): positive arithmetic measure on
   ([0,1]\times[0,\infty)), uniquely determined by its mixed moments.
2. (
u_{AHVR,\chi}): zero-counting measure on the ordinate line, recovered
   from the AHVR Poisson-kernel limit.
3. (K_{GP}): Gram matrix of arithmetic monomial features.
4. (K_{AHVR}): positive Poisson-kernel quadratic form on compactly
   supported test functions.

P_COHERENCE must prove a specified transform/intertwiner between these
objects; it must not identify them by notation or analogy.

## 6. Consequence for P-ADMISSION

The finite P-functional has a canonical Riesz representative in the GP
Gram geometry, as derived in
`P_ADMISSION_GP_RIESZ_REPRESENTATION.md`. This is a finite-dimensional
linear-algebra result and does not require AHVRPNT.

AHVRPNT can later provide an independent spectral realization of that
representative only after the test-function transform and pairing identity
are constructed.

## 7. Exact source references

- `AHVRPNT.lean`: top-level zero-counting measure reconstruction.
- `AHVRPrimeMoments.lean`: absolutely convergent von-Mangoldt prime-power
  moments and Euler-germ derivatives.
- `AHVRPrimeSpectral.lean`: positive Poisson kernel and weak zero-measure
  convergence.

No theorem in these inspected files directly identifies the AHVRPNT measure
with (mu_{GP}), and no such identification is claimed here.
