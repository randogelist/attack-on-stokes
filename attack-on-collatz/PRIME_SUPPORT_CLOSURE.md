# Collatz prime-support closure

## Exact source target

```text
package: attack-on-collatz
target:  +AttackOnCollatz.PrimeSupportClosure:leanArts
root:    AttackOnCollatz.COLLATZ_A_TIER_PRIME_SUPPORT_CLOSURE
```

The receiving theorem has two inputs:

```text
Certificate.BasinPrimeSupport
Certificate.DescendingUnsupportedPrimeSupport
```

It concludes `Certificate.PositiveCollatz` for the shortcut map already used by
the package.

## Support statement I — backward-basin prime support

For every positive target `a` outside `0 mod 3`, there must be a prime `p` and
a finite step count `s` such that

```text
iterate s p = a.
```

This bare existential statement is logically equivalent to the finite-window
input `EffectiveAHVRPNTBasinPrime`. One witness produces the singleton selector
window `{p}`; Lean then checks primality and the exact orbit equation. The
finite-window representation therefore adds a checkable data format, not a
stronger mathematical hypothesis.

The name AHVR/Mazur indicates the intended analytic construction route. No
existing asymptotic or zero-density result is silently identified with this
pointwise basin-support statement.

## Support statement II — descending unsupported-prime support

A prime `p > 2` is called unsupported when no strict smaller-prime coalescence
certificate has been supplied for it. The second input says:

```text
for every unsupported prime p,
there is an unsupported prime q with q < p.
```

Natural-number well-foundedness makes such a support empty: a nonempty support
would have a least element, while the hypothesis produces a smaller one. The
module proves that this statement is logically equivalent, classically, to
existence of the strict `PrimeDescentGenerator` used by the earlier certificate
spine.

This is the exact least-bad-prime support obstruction. A density-zero theorem
for bad starting values does not by itself imply it: a zero-density set may
still be nonempty and have a least element.

## Closure chain

```text
BasinPrimeSupport
  <-> finite checked AHVR basin windows

DescendingUnsupportedPrimeSupport
  <-> strict smaller-prime descent generator

both support statements
  -> certificate-system soundness
  -> PositiveCollatz
```

All orbit transfer, escape from `0 mod 3`, prime induction, and coalescence
transfer are inherited from the existing checked certificate spine.

## Current obligations

The reduction does not prove either support statement. The remaining work is:

1. construct backward-basin prime support pointwise for every admissible target;
2. prove the no-minimal-unsupported-prime descent statement from a genuinely
   arithmetic prime-support theorem.

The second item is the clean interface for an AHVRPNT-style prime-support
attack. Any proposed analytic input must be shown to produce a smaller
unsupported prime from an arbitrary unsupported prime; average density alone
is insufficient.

## Evidence boundary

```text
source commit: df2533d17313246172a3265c5d3bca077299480b
worker:        leaner-e-08
request:       collatz-prime-support-closure-df2533d-e08-r1-20261207
submission:    acknowledged
scheduler run: unknown at the single request-bound observation
native result: unknown
```

Prepared source is not a verified Lean work pass. A work pass would remain
separate from final certification, database admission, and publication. No
assistant-local Lean or Lake execution was used.
