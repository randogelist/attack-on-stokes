# Universal analytic `minFac` GP identity atlas

**Branch:** `main`  
**Classification:** `STATIC_STRONG_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** prepared Lean source only. The analytic targets have no
assigned native worker and no observed native work pass. The statements below
must not be read as a faster factorization algorithm or a computed value of
`Nat.minFac`.

Primary sources:

```text
attack-on-primes/MinFacGP.lean
attack-on-primes/MinFacGPKernel.lean
attack-on-primes/MinFacGPGibbs.lean
attack-on-primes/MinFacGPAnalytic.lean
attack-on-primes/MINFAC_GP_ENCODING.md
```

This package gives a parameter-free spectral, covariance, thermodynamic, and
differential representation of the least factor of every integer `N > 1`.

---

## 1. Exact divisor-spectrum ground state

Define the finite nontrivial-divisor spectrum

```text
Sigma_N = {q : 2 <= q <= N and q divides N}.
```

The exact reversible theorem is:

```lean
MinFacGP.MINFAC_EQ_IFF_DIVISOR_GP_GROUND_STATE:
  q = Nat.minFac N
    <-> IsGroundState (divisorSupport N) q,
```

for `1 < N`.

Thus `Nat.minFac N` is not merely approximated by the spectrum. It is its
unique least occupied point.

Strength class:

```text
finite exact arithmetic identity;
no project research axiom;
no selected numerical example;
no asymptotic premise.
```

---

## 2. Exponential feature and Gram kernel

For real `s` and spectral point `q`, define

```text
phi_s(q) = exp(-s q).
```

The divisor GP kernel is

```text
K_N(s,t) = sum_{q in Sigma_N} phi_s(q) phi_t(q)
         = sum_{q in Sigma_N} exp(-(s+t)q).
```

The finite Euclidean feature vector is

```lean
MinFacGP.Analytic.featureVector N s.
```

The exact identity

```lean
kernel_eq_inner_featureVector:
  K_N(s,t) = <Phi_N(s), Phi_N(t)>
```

implies that every finite evaluation matrix is literally a Gram matrix:

```lean
kernelMatrix_eq_gram.
```

Therefore:

```lean
kernelMatrix_posSemidef
kernel_isPositiveSemidefinite
DIVISOR_GP_COVARIANCE_KERNEL.
```

The full kernel statement is:

```text
K_N is symmetric and positive semidefinite for every integer N.
```

This makes `K_N` a valid finite-rank covariance kernel before choosing any
probability-space realization.

---

## 3. Variance as divisor partition function

The diagonal kernel is

```text
V_N(s) = K_N(s,s)
       = sum_{q in Sigma_N} exp(-2 s q).
```

The source proves:

```text
V_N(s) >= 0 for every N,s;
V_N(s) > 0 for N > 1;
V_N is a finite Laplace transform of the divisor counting measure.
```

Writing `m = Nat.minFac N`, define

```text
Vtilde_N(s) = exp(2 s m) V_N(s)
            = sum_{q in Sigma_N} exp(-2s(q-m)).
```

The ground-state term is exactly one and every strictly higher divisor mode
decays. Hence:

```lean
normalizedVariance_tendsto_one:
  Vtilde_N(s) -> 1 as s -> +infinity.
```

This is an exact finite-spectrum concentration theorem.

---

## 4. Free-energy recovery

Define

```text
F_N(s) = -log(V_N(s)) / (2s).
```

For nonzero `s`, the source proves the exact identity

```text
F_N(s)
  = m - log(Vtilde_N(s))/(2s).
```

Since the normalized logarithmic correction vanishes,

```lean
freeEnergy_tendsto_minFac:
  F_N(s) -> Nat.minFac N.
```

Equivalently:

```text
Nat.minFac N
  = -lim_{s -> infinity} log K_N(s,s)/(2s).
```

This is the zero-temperature Laplace principle for the finite divisor measure.
It is an analytical encoding, not an assertion that evaluating the partition
function is computationally cheaper than divisibility testing.

---

## 5. Gibbs-mean recovery

Define the first spectral moment

```text
M_N(s) = sum_{q in Sigma_N} q exp(-2s q)
```

and Gibbs mean

```text
G_N(s) = M_N(s)/V_N(s).
```

The normalized numerator converges to the unique ground-state value while the
normalized denominator converges to one. Therefore:

```lean
gibbsMean_tendsto_minFac:
  G_N(s) -> Nat.minFac N.
```

This identifies the least factor as the zero-temperature expectation of the
finite divisor spectrum.

---

## 6. Exact logarithmic-slope identity

Finite termwise differentiation gives

```text
V_N'(s) = -2 M_N(s).
```

Because `V_N(s) > 0`, the source proves:

```lean
logarithmicSlope_eq_gibbsMean:
  -1/2 * d/ds log V_N(s) = G_N(s).
```

Consequently:

```lean
logarithmicSlope_tendsto_minFac:
  -1/2 * d/ds log K_N(s,s) -> Nat.minFac N.
```

The Gibbs coordinate and logarithmic-slope coordinate are equal at every finite
parameter, not merely asymptotically equivalent.

---

## 7. Five-face analytical identity

For every integer `N > 1`, the package assembles:

```text
Nat.minFac N
  = unique divisor ground state
  = free-energy limit
  = Gibbs-mean limit
  = logarithmic-slope limit,
```

while the exponential divisor kernel is a covariance kernel and its normalized
variance converges to the unit ground-state mass.

The bundled source theorem is:

```lean
MinFacGP.Analytic.FULL_ANALYTIC_MINFAC_ENCODING:
  1 < N -> FullAnalyticMinFacEncoding N.
```

The expanded endpoint simultaneously supplies:

```lean
FULL_ANALYTIC_MINFAC_ENCODING_EXPANDED:
  covariance kernel
  and free-energy recovery
  and normalized-variance recovery
  and Gibbs-mean recovery
  and logarithmic-slope recovery.
```

This is one of the strongest unconditional finite-arithmetic identity packages
in the repository: it is universal in `N` and uses no record-prime hypothesis,
Mersenne specialization, progression scan, or selected arithmetic axiom.

---

## 8. Relation to the discrete first-hit encoding

The repository now has two exact but different `minFac` encodings:

```text
discrete first-hit encoding:
  q = minFac N iff q is the first active divisor coordinate;

analytic spectral encoding:
  minFac N is recovered as ground state, free energy,
  Gibbs mean, and logarithmic slope.
```

The discrete encoding is pointwise and finite. The analytic encoding replaces
the ordered first-hit readout with concentration of a finite exponential
spectrum. Neither representation by itself supplies computational compression.

---

## 9. Quantitative finite-parameter frontier

The B-Tier estimate recorded in the source note is:

```text
0 <= Vtilde_N(s)-1 <= (|Sigma_N|-1) exp(-2s)
```

for nonnegative `s`. It would imply

```text
m - log |Sigma_N|/(2s) <= F_N(s) <= m.
```

Using `|Sigma_N| <= N`, any `s > log N` would give

```text
m - 1/2 < F_N(s) <= m,
```

and hence the finite-parameter exact readout

```text
Nat.minFac N = ceil(F_N(s)),  for s > log N.
```

The asymptotic identities are present in prepared Lean source. The explicit
remainder inequality and ceiling theorem remain a separate quantitative source
layer and must not be reported as current compiled endpoints.

---

## 10. Scope exclusions

The package does not claim:

```text
a faster factorization algorithm;
a reduced arithmetic evaluation cost;
a record-prime certificate;
a specific value of minFac N;
a dyadic-window or progression restriction;
a killed-shift/nilpotency construction;
a probabilistic sampling algorithm;
a native work pass or final certification.
```

A covariance-kernel identity establishes positivity of finite evaluation
matrices. It does not automatically provide an efficient physical or numerical
sampler whose observation reveals the ground state at lower complexity.

---

## 11. Evidence boundary

Prepared audit surfaces exist for the base, Gibbs, kernel, and consolidated
capstone modules:

```text
MinFacGPWorkCheck.lean
MinFacGPGibbsWorkCheck.lean
MinFacGPKernelWorkCheck.lean
MinFacGPAnalyticWorkCheck.lean.
```

No native worker is assigned to these analytic targets in the source register.
No assistant-local Lean, Lake, kernel audit, hashing, or computational
`minFac` evaluation was performed for this atlas.
