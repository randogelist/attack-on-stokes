# Research priority — classical universal SCHANUEL

The sole Schanuel acceptance target is [SCHANUEL](SCHANUEL/README.md):
for every finite Q-linearly independent complex tuple, the generated field
containing the tuple and its exponentials has transcendence degree at least
the tuple length. Stronger restricted FDSP2 results are optional supporting
work, not prerequisites. The repository-wide MMSM goal remains unchanged.

---

# Irrationality-operator

Status: supporting research directory. The lacunary-family intermediate spine
and its concrete cubic specializations have source and native work-check records.
See FAMILY_CERTIFICATE.md, CONCRETE_WITNESS.md, WITNESSED_FAMILY.md and
ADMISSION_EVIDENCE.json for
the exact statements and current evidence. Final certification and database
admission are separate.

This is a supporting research directory. It does not change the frozen
MMSM project goal in ../PROJECT_GOAL.txt or the native execution contract.

## Research interface

For a nonnegative self-adjoint operator D and a unit vector v, set

    R_v(r) = <v, (D + r I)^(-1) v>, r > 0.

The maximal logarithmic resolvent divergence target is

    lim_(r -> 0+) log(R_v(r)) / log(1/r) = 1.

Equivalently, the spectral measure of v has zero upper local dimension at
the spectral origin. This may hold without a zero eigenvalue.

The intended interfaces are AHVR, AHVRPNT, HVR, positive moment measures,
Hankel determinants, and Padé approximants. Arithmetic identification and
quantitative reconstruction hypotheses must be kept explicit.

## Current endpoint

AHVR_ARITHMETIC_DENOMINATOR_ADMISSION

For a positive measure sigma of infinite compact support in [0,infinity),
let P_n be its monic orthogonal polynomial and Q_(n-1) the associated
second-kind polynomial. At a fixed negative rational x define

    F(x) = integral (x-u)^(-1) d sigma(u)
    E_n(x) = |P_n(x) F(x) - Q_(n-1)(x)|.

The target is to construct positive scaling factors c_n with

    c_n P_n(x), c_n Q_(n-1)(x) in Z,
    liminf_(n -> infinity) c_n E_n(x) = 0.

Strict positivity of E_n then rules out rational F(x).
This is a conditional criterion, not a proof of irrationality for actual
Dirichlet-zero spectral resolvents. Denominator admission for those
independently defined values remains open.

## Infinite witnessed cubic family

For every integer base b >= 2, the value

    alpha_b = sum_(j >= 0) 1/(b^(3^j)+1)

is irrational and has the explicit integer witness

    q_(b,n) = b^(3^n)+1,
    p_(b,0) = 1,
    p_(b,n+1) = (b^(2*3^n)-b^(3^n)+1)*p_(b,n)+1,
    0 < q_(b,n)*alpha_b-p_(b,n) <= 3/b^(2*3^n).

The family strictly decreases with b. Reindexing by b=k+2 therefore gives
an infinite range of distinct irrational values, each with a quantitative
witness at every n. Intermediate.Bridge13 assembles the universal family.
The first indexed member is exactly the earlier concrete constant.
See [WITNESSED_FAMILY.md](WITNESSED_FAMILY.md) and its numerical certificate.

## Concrete cubic specialization

The explicit value

    alpha = sum_(j >= 0) 1/(2^(3^j)+1)

has integer approximants with

    a_n = 2^(3^n), q_n = a_n+1,
    p_0 = 1, p_(n+1) = (a_n^2-a_n+1)*p_n+1,
    0 < q_n*alpha-p_n <= 3/4^(3^n).

Intermediate.Bridge08 specializes the complete family theorem to alpha.
Intermediate.Bridge09 supplies the explicit all-index residual bounds and
combines them with irrationality. See [CONCRETE_WITNESS.md](CONCRETE_WITNESS.md)
for the exact statement, numerical certificate, and evidence. The denominator
recurrence uses a^3+1=(a+1)(a^2-a+1). This constructed value is a concrete
specialization; the independently defined AHVR denominator target above remains
its own research endpoint.

## Benchmark: constructed dyadic spectrum

For an integer p >= 2, the positive trace-class diagonal operator with
eigenvalues p^(-2^j), j >= 0, gives

    H_p(1) = sum_(j >= 0) 1/(p^(2^j) + 1).

An elementary denominator certificate uses
A_N = p^(2^(N+1)), q_N = A_N - 1, and the factorization

    q_N = (p-1) product_(j=0)^N (p^(2^j)+1).

If b_N = 1 + q_N sum_(j=0)^N 1/(p^(2^j)+1), then b_N is an integer
and 0 < b_N - q_N H_p(1) <= 2/(A_N+1). The upper bound follows from
the first tail term, and strict positivity from comparison of the
remaining dyadic tail to the full geometric series with ratio 1/A_N.
Thus H_p(1) is irrational. This is a constructed operator, not the
original AHVR zero spectrum.

The package's independent intermediate targets are registered in lakefile.toml.
The original conditional FamilyCertificate target remains available; the
complete family assembly is Intermediate.Bridge07 and its concrete witness
extension is Intermediate.Bridge09. The infinite witnessed family is
Intermediate.Bridge13. See INTERMEDIATE_ADMISSION.md
for edge-first, bridge-second ordering and the workers 05/09 submission record.


## PARTIAL_SCHANUEL — FDSP₂ exponential-transcendence extension

The opt-in package [PARTIAL_SCHANUEL](PARTIAL_SCHANUEL/README.md) develops a restricted numerical Schanuel-type theorem from the FDSP₂ branch-shift family. Its canonical proof chain is [DEPENDENCY_CHAIN.md](PARTIAL_SCHANUEL/DEPENDENCY_CHAIN.md). The prelean Lean source is registered as the non-default `PartialSchanuel` library. Its Ax and generic-specialization providers remain explicit and unproved; no native verification or certification is claimed.


## Classical SCHANUEL — universal research target

The Schanuel research program is now organized around the classical universal
conjecture, with acceptance criterion

    trdeg_Q Q(z_1,...,z_n, exp(z_1),...,exp(z_n)) >= n

for every finite Q-linearly independent tuple in C.

The canonical target, finite-selection formulation, proof spine, endpoint
register and B-Tier file are in [SCHANUEL/README.md](SCHANUEL/README.md).
The equivalent finite-selection theorem is the preferred formal endpoint:
select n algebraically independent observations from the 2n values and
exponentials.

The following directories are supporting subprograms, not acceptance gates:

- [FDSP2_HYPERTRANSCENDENCE](FDSP2_HYPERTRANSCENDENCE/README.md): structured
  functional/germ independence and continuum dilations.
- [PARTIAL_SCHANUEL](PARTIAL_SCHANUEL/README.md): restricted FDSP2 finite
  mixed-rank result, with its stronger +1 target and explicit providers.
- [PARTIAL_PARTIAL_SCHANUEL](PARTIAL_PARTIAL_SCHANUEL/README.md): restricted
  full paired-independence target.
- PAIRWISE_PARTIAL_SCHANUEL: pairwise branch specialization work recorded
  under PARTIAL_PARTIAL_SCHANUEL.

Do not require the +1 bound, full 2n independence, pairwise results, an
infinite family, or a generic exceptional-set theorem to solve classical
SCHANUEL. Import a supporting endpoint only through a proved adapter whose
hypotheses cover an arbitrary finite Q-linearly independent tuple.

This research directory does not change the repository-wide MMSM goal in
../PROJECT_GOAL.txt or the native execution contract.
