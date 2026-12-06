# Finite-observation majorant for QUANTUM_EXCLUSION

**Branch:** main · **Target:** B-Tier · **Evidence:** prepared source, uncompiled.

The finite-observation route extends the published MMSM–QUANTUM_EXCLUSION
package without changing the frozen mathematical goal or provider pin.

For each dimension/domain case i, viscosity nu, and finite horizon n,
the physical action profile defines

```text
B(i,nu,n) = { a | A(i,nu,n,a) = infinity }.
```

Choose finite-observation upper bounds U(i,nu,n,N) in ENNReal. The
new named analytical interfaces are

```lean
ObservationalSoundness mu A U :
  forall n N, mu {a | A n a = infinity} <= U n N

ObservationVanishing U :
  forall n, (infimum N, U n N) = 0
```

From these assumptions the source derives **zero defect**, using only the
countable union identity for the physical bad set:

```lean
BTierLeanTreeMirror.QUANTUM_EXCLUSION.zeroDefect_of_observations
```

The all-cell receiver is

```lean
BTierLeanTreeMirror.MMSM.MMSM_of_observation_bounds
```

It additionally takes native exact-readout soundness, the measured selected
event, the identification of physical regularity with finite action, and
the separately quantified null gap from physical regular data to the
selected global GGH trace image.

## Proposed Gaussian provider (paper-level only)

For one horizon n, suppose a fixed Gaussian datum in a Hilbert realization H
is decomposed as a finite covariance projection m_N(Z_N) plus an independent
remainder eta_N with E||eta_N||_H^2 = t_N -> 0.

Assume the finite-horizon regularity set is covered by open relative balls
U(n,j)=B_H(c(n,j),R(n,j)) intersect X, with a complete certificate catalogue.
For the first N+1 balls, define the positive internal margin

```text
r(n,N,z) = max_{j<=N} (R(n,j)-||m_N(z)-c(n,j)||_H)_+.
```

Then a conditional Markov argument suggests the explicit upper bound

```text
U(n,N) = E_{Z_N}[min(1, t_N/r(n,N,Z_N)^2)]
```

with the integrand defined as one when r=0.

For a datum outside the regularity set, lying in any certificate ball is
impossible. Conditional on the finite projection, the event of such a bad
datum is bounded by the probability of a remainder at least r. This is
the proposed soundness bridge; exact independence, remainder moments and
measurability must be proved for the native data law.

**Critical distinction:** The upper bound need not tend to zero merely
because t_N tends to zero. A regularity certificate margin may also shrink.
The limit of the proposed bound can equal the nonzero exceptional probability.
Proving ObservationVanishing is the unresolved probabilistic/PDE work,
not a consequence of Gaussianity or dense certificates alone.

## Work split

- **Edge QE-O1:** native event and certificate-ball soundness.
- **Edge QE-O2:** conditional Gaussian remainder bound with its exact covariance
  and finite-dimensional density.
- **Edge QE-O3:** show inf_N U(i,nu,n,N)=0 for every finite horizon n.
- **Bridge QE-O4:** combine O1–O3 into the source theorem
  zeroDefect_of_observations.
- **Bridge QE-O5:** identify the action domain with physical regularity and
  prove the null selected-GGH trace gap to feed MMSM_of_observation_bounds.

The source already prepares the logical O4/O5 receivers. O1, O2 and O3
are open native provider tasks; O5 still requires physical/GGH inputs.
No Lean or Lake executed, no compile request submitted, and no proof
certification claimed.

The infimum over N is taken **inside** the horizon quantifier:
forall n, inf_N U(n,N)=0. No interchange with a supremum over horizons.
