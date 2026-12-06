# Zeta(7): explicit carry witnesses

Status: NATIVE_WORK_PASS at source
`bf3cac4811d409d24602932ced722f83a1ec6bd5`. The full carry target finished
on assigned `leaner-e-01` with native build exit 0.
[Exact native job](https://github.com/randogelist/test/actions/runs/47644752759/job/146067046466)
and [request-bound observation](ZETA7_CARRY_NATIVE_WORK_PASS.json).
The earlier diagonal equivalence pass remains
[recorded separately](ZETA7_DIAGONAL_NATIVE_WORK_PASS.json).
Cofinal nonzero carries remain an explicit unproved input. This work pass
does not establish unconditional irrationality or final certification.

## 1. Exact integer construction

Keep the existing Euler numerator A_J, denominator D_J and width W_J.
For k >= 2 define

```text
t_k = (2*k!*A_(k*k) + D_(k*k)) div (2*D_(k*k))
Delta_k = t_(k+1) - (k+1)*t_k.
```

All operations are integer arithmetic. The first expression rounds the
factorial-scaled rational lower endpoint to its nearest integer, choosing
the upper integer at a tie. Its positive denominator is already proved.

The new rounded-endpoint theorem states that failure of the diagonal check
forces

```text
|k!*zeta(7) - t_k| < 1/(k+2).
```

It uses the actual zeta enclosure and the proved bound on enclosure width
plus safety margin. The two ways to fail a cell check select respectively
the lower cell integer and the upper cell integer under rounding.

## 2. A nonzero carry constructs a witness

If the checks at k and k+1 both fail, the integer Delta_k satisfies

```text
|Delta_k| < (k+1)/(k+2) + 1/(k+3)
          = 1 - 1/((k+2)*(k+3)) < 1.
```

Therefore Delta_k=0. Contrapositively, for k>=2,

```text
Delta_k != 0
  -> eulerCheck(k,k*k)=true OR eulerCheck(k+1,(k+1)*(k+1))=true.
```

The executable function `carryWitnessIndex k` returns k when its check
passes and k+1 otherwise. Its correctness theorem, given a nonzero carry,
proves that the returned index is in [k,k+1] and that its diagonal check
passes. A nonzero carry modulo any integer modulus also supplies this
certificate; primality is unnecessary for the local soundness result.

## 3. Exact finite certificates

The passed source includes ordinary `by decide` proofs for

```text
eulerCheck 4 16 = true
roundedEuler 4 = 24
roundedEuler 5 = 121.
```

The carry identities then follow by rewriting the finite rounded values:

```text
eulerCarry 4 = 1
eulerCarry 4 % 2 != 0.
```

The finite diagonal witness covers N<=4 only. These finite computations do
not establish arbitrarily large successful indices. Their decision proofs
were accepted by the assigned native worker as part of the full target.

## 4. Positive Euler evaluation

The positive rational coefficients H_m(n) satisfy

```text
H_0(n)=1
H_m(0)=0 for m>=1
H_m(n)=H_m(n-1)+H_(m-1)(n)/n for n>=1.
```

For the seventh-power finite differences,

```text
d_j = H_6(j+1)/(j+1)
eulerPartial(J) = sum_(j<J) H_6(j+1)/((j+1)*2^(j+1)).
```

The new positive-evaluation module supplies finite algebraic proofs of
this identification with the existing Euler sum. No replacement zeta
value or assumed harmonic identity enters the carry receiver. The
recurrence can be evaluated by retaining coefficient rows; no runtime
benchmark or optimized implementation performance is asserted here.

The underlying finite binomial-harmonic identity is classical; see
Necdet Batir, [On some combinatorial identities and harmonic sums](https://arxiv.org/abs/1703.06401).
The formal module uses its own finite proof rather than an external theorem
axiom for that identity.

## 5. Open arithmetic input and conditional endpoint

`CofinalCarryCertificate` means

```text
forall N, exists k >= max(N,2), eulerCarry k != 0.
```

The passed receiving chain is

```text
CofinalCarryCertificate
  -> DiagonalEulerCertificate
  -> Irrational (oddZeta 3).
```

No inhabitant of `CofinalCarryCertificate` is supplied. In particular,
finite positive sums, one nonzero carry and successful native compilation
do not prove this cofinal assertion. Proving nonzero carry residues along
an unbounded sequence remains the mathematical research obligation.

## 6. Native work target

```text
repository: randogelist/attack-on-stokes
package: attack-on-zeta
target: +OddZetaConditional.Zeta7CarryWitness:leanArts
assigned worker: leaner-e-01
```

The target imports both the rounded-endpoint proof and the positive Euler
evaluation module. Request `zeta7-carry-witness-bf3cac48-e01-r2` at Test
commit `598464956dd2d93c58a7399dbfeb2330f3645c1f` binds the passed source
revision above. Native execution finished at 2026-12-06T11:37:42.716971+00:00.

The native log records actual builds of `Zeta7RoundedEuler` (3.9 seconds)
and `Zeta7CarryWitness` (2.6 seconds), then successful completion of the
3678-job target closure. `Zeta7PositiveEuler` was built in the earlier r1
attempt and reused as a compatible import. The r1 failure was a missing
real-type annotation in the rounded-endpoint proof; r2 contains that repair.

This observation does not supply a theorem-level axiom audit, final
certification, database admission, or a published binary. The pinned
foundation, compatible native E: caches, project goal and provider pin are
unchanged.
