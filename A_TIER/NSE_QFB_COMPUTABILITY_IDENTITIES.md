# NSE, QFB, Fourierman, infinitesimal-time, and computability identity atlas

**Branch:** `main`  
**Classification:** `STATIC_STRONG_IDENTITY_ADDENDUM`  
**Inspected source through:** `2f70d6de733e5e9012628f9fb61ff81e6ac76234`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** source catalogue only. Historical receipts remain bound to
their exact sources. No current-source native work pass, final certification,
database admission, or theorem-binary publication is asserted by this file.

This addendum records the strongest PDE/action/computability identities that sit
between the native Navier–Stokes trajectory, the QFB/Fourierman criteria,
QUANTUM_EXCLUSION, MMSM, and finite certificate machines.

The central distinction is:

```text
an exact equivalence of criteria
  is not an inhabitant of the criteria;

a generic computability receiver
  is not a recursive implementation;

a finite-horizon action identity
  is not a universal regularity proof.
```

---

# 1. Native periodic action and maximal lifetime

Primary source:

```text
PriorityBase/CanonicalIdentities/XRegular.lean
```

For viscosity `ν > 0`, a smooth solenoidal mean-zero datum `a`, and the native
spherical Galerkin family, define the viscosity-normalized action density from
the square of the canonical enstrophy quantity. The exact action is compared to
the physical dissipation along one specified maximal classical trajectory.

The main comparison object is:

```lean
AttackOnStokes.XRegular.T3_ACTION_COMPARISON.
```

It packages:

```text
preterminal eventual boundedness of projected action;
pointwise lower comparison with physical dissipation;
measurability of each finite-cutoff density;
terminal divergence of exact action.
```

From this comparison the source proves the exact finite-horizon lifetime
criterion:

```lean
T3_ACTION_FINITE_IFF_BEFORE:
  actionLimit(torusDensity ν a, T) < ∞
    ↔ T lies strictly before the maximal lifetime.
```

The complementary endpoint is:

```lean
T3_ACTION_TOP_IFF_AT_OR_AFTER:
  actionLimit(torusDensity ν a, T) = ∞
    ↔ the maximal lifetime is at or before T.
```

The borderline time equal to a finite maximal lifetime is on the divergent side.
No terminal value of the trajectory is required.

The escape theorem strengthens failure of finiteness to eventual budget escape:

```lean
T3_ACTION_EVENTUALLY_EXCEEDS.
```

At or after a finite lifetime, every prescribed finite action budget is exceeded
by all sufficiently large cutoffs.

---

# 2. Exact action-domain / regularity identity

Define the periodic action domain by finiteness of every positive integer
horizon:

```lean
torusX ν hν =
  {a | ∀ n, actionLimit (torusDensity ν hν a) (n + 1) < ∞}.
```

The source proves:

```lean
AttackOnStokes.XRegular.T3_X_EQ_REGULAR:
  torusX ν hν = {a | Regular3 ν a.val}.
```

This is one of the strongest direct NSE identities in the repository. It
identifies the entire cofinal-horizon action domain with the ordinary global
regularity domain in the registered periodic solution class.

It remains scoped to the exact native definitions and provider stack used by
`XRegular`. It does not automatically identify every abstract action profile in
`QUANTUM_EXCLUSION` with ordinary NSE regularity.

The same source proves physical uniqueness in the chosen pressure gauge:

```lean
T3_GLOBAL_PAIR_UNIQUE.
```

Two registered global smooth velocity/pressure pairs with the same datum agree
at every nonnegative time.

---

# 3. QFB single-window reduction

The calibrated periodic restart time is:

```text
torusQFBWindow(ν,a)
  = ||a||_2^4 / (8 π^2 ν^5).
```

The exact source equality is:

```lean
AttackOnStokes.XRegular.torusQFBWindow_eq.
```

The strict native restart theorem collapses the cofinal-horizon action criterion
to one datum-dependent window:

```lean
T3_QFB_ACTION_IFF_REGULAR:
  actionLimit(torusDensity ν a, torusQFBWindow ν a) < ∞
    ↔ Regular3 ν a.val.
```

Equivalently:

```lean
T3_MEM_X_IFF_QFB_ACTION:
  a ∈ torusX ν hν
    ↔ the single QFB-window action is finite.
```

The identity includes the zero-window case. At a hypothetical finite lifetime
equal to the QFB window, the action is divergent.

This single-window reduction is specific to the calibrated periodic restart.
Other domains retain cofinal-horizon criteria until an analogous native restart
window is proved.

---

# 4. Abstract action-comparison theorem

`XRegular/Comparison.lean` and `XRegular/B-Tier.txt` isolate the
geometry-independent structure behind the periodic theorem.

An `ActionComparison` relates:

```text
projected nonnegative densities q_N(t);
exact physical density b(t);
maximal lifetime τ;
preterminal eventual boundedness;
pointwise affine lower comparison;
terminal divergence.
```

The abstract consequences include:

```text
ActionComparison.before
ActionComparison.escape
ActionComparison.same_window
ActionComparison.cofinal_windows
ActionComparison.single_window
DOMAIN_X_EQ_REGULAR_OF_COMPARISON.
```

This is the reusable theoremic core for dimensional and domain extensions. A
new domain must still supply its actual approximation, comparison, continuation,
and lifetime/regularity equivalence.

The all-dimensional flat-product program uses the critical density

```text
q_N(t) = ν^(-3) ||u_N(t)||_{Ḣ^((d-1)/2)}^4.
```

The B-Tier derivation gives the intended identity

```text
X^Fourier_{d,Ω,ν} = REGULAR_{d,Ω,ν}
```

under the stated Fourier, Sobolev, restart, and convergence providers. That
general realization is not silently supplied by the periodic `T^3` theorem.

---

# 5. Weak Fourierman same-trajectory criterion

The historical theorem root is:

```lean
MethbokeAddon.WeakFouriermanB.Weak_Fourierman_B.
```

Its scope is one smooth periodic datum and one specified maximal classical
trajectory. Finiteness of the registered squared full-Fourier enstrophy budget
on the initial QFB window implies:

```text
infinite maximal lifetime;
existence of a global smooth NSE velocity/pressure pair;
agreement with the original maximal trajectory and pressure gauge.
```

The theorem is a same-trajectory continuation statement. It is not a claim that
the budget is finite for every datum.

The current dimensional objective is to extend the exact Fourier functional and
same-trajectory conclusion to every finite `d ≥ 2`, both `T^d` and `R^d`. The
whole-space data and Fourier normalization require separate construction; the
historical `T^3` endpoint does not itself prove the dimensional extension.

---

# 6. QFA qualitative restart closure

Source:

```text
PriorityBase/CanonicalIdentities/XRegular/QFAQualitativeRestart.lean
```

The root

```lean
AttackOnStokes.QFAEquivalence3.Qualitative
  .QFA3_QUALITATIVE_FROM_SUBCRITICAL
```

has the exact form:

```text
nonzero Leray–Hopf existence
+ smooth tails on the calibrated subcritical H1 restart class
+ tail energy equality on that class
+ unique future on that class
------------------------------------------------------------
PhysicalRoot.QuasiFeffermanA.
```

The theorem uses the native restart assembler to recover the original sharp
cutoff and the full energy-data class. The three tail clauses remain separately
dischargeable hypotheses.

This is stronger and more precise than taking the final QFA root as one opaque
axiom: it identifies the exact subcritical providers that suffice.

---

# 7. Bottom-up QFA3 closure architecture

Primary sources:

```text
XRegular/QFAComparisonEdges.lean
XRegular/QFAClosureEdges.lean
XRegular/QFACalibratedContinuation.lean.
```

The bottom-up graph distinguishes the following interfaces:

```text
C01  dense calibrated test graph;
C03  moving finite tests converging in graph and time-derivative norms;
C04  integrability and convergence of weak work;
C05  kinetic, signed-cross, and gradient-polarization identities;
R01  uniform exact H1 restart cover;
R02  tail energy equality and every-competitor future uniqueness;
S03  local smooth readout in the native pressure gauge;
S04  glued positive-time smoothness;
U05  exact weak-path existence.
```

Several algebraic and receiving edges are theoremic. The analytical provider
statements remain explicit.

Named closure roots include:

```lean
edge_native_root
edge_clause_root
edge_hybrid_root
edge_periodic_root
conditional_QFA3_native
conditional_QFA3_merged.
```

The native closure has the schematic form:

```text
calibrated graph density
+ moving-test/work/kinetic comparison edges
+ calibrated continuation edges
+ local smooth readout and gluing
+ weak existence
---------------------------------------------
PhysicalRoot.QuasiFeffermanA.
```

No theorem above assumes the final QFA root as an input.

---

# 8. Domain equivalence and QNSED routes

The periodic/whole-space equivalence is decomposed into two obstruction
transfers:

```text
PeriodicToWhole3
WholeToPeriodic3.
```

The source proves:

```lean
edge_domains:
  both obstruction transfers
    -> ∀ ν > 0, R3 NSE_A ν ↔ T3 NSE_B ν.
```

Thus the equivalence itself is not treated as an unexplained additional axiom.

Further conditional roots are:

```lean
edge_qnsed_root
edge_transfer_root.
```

They preserve the exact case-dependent recovery interfaces of the QNSED
architecture and the separate QFB tail-transfer hypotheses.

No domain transfer is needed when each MMSM or regularity cell is discharged
directly.

---

# 9. Infinitesimal-QF / positive-time-strong identity

Primary register:

```text
endpoints/QF_INFINITESIMAL_TIME.md
```

For an explicit `QFTimeProvider`, define:

```text
HasInfinitesimalQFTime P x :=
  ∀ ε > 0, P.certifiedFrom x ε

IsStrongForPositiveTime P x :=
  ∀ t > 0, P.strongAt x t.
```

The core theorem is:

```lean
hasInfinitesimalQFTime_iff_isStrongForPositiveTime.
```

It gives the exact set equality:

```text
infinitesimalQFSet P = positiveTimeStrongSet P.
```

This is an ordinary zero-time germ statement. It introduces no nonstandard
infinitesimal number.

Registered dimensional endpoints are:

```text
QF_INFINITESIMAL_TIME_T3
QF_INFINITESIMAL_TIME_R3
QF_INFINITESIMAL_TIME_TORUS_ANY_DIMENSION
QF_INFINITESIMAL_TIME_WHOLE_SPACE_ANY_DIMENSION
QF_INFINITESIMAL_TIME_ALL_DIMENSIONS_BOTH_DOMAINS.
```

The whole-space and all-dimensional providers remain separate inputs.

---

# 10. Infinitesimal-time interconnection with QE and MMSM

`QFActionBridge` identifies the existing finite-horizon action domain with the
preimage of the QF zero germ. The source network then derives:

```text
action domain
  = infinitesimal-QF preimage
  = positive-time-strong preimage;

bad set
  = complement of those equivalent sets;

ZeroDefect
  ↔ full mass of the infinitesimal-QF preimage
  ↔ full mass of the positive-time-strong preimage.
```

It also transports certificate exhaustion and finite-observation bounds to the
same canonical set.

Named capstones include:

```lean
QUANTUM_EXCLUSION_AT_INFINITESIMAL_TIME
frontier_iff_positiveTimeStrong_full_mass_and_null_gap
frontier_iff_infinitesimalQF_full_mass_and_null_gap
BTierLeanTreeMirror.MMSM.MMSM_iff_positiveTimeStrong_full_mass_and_null_gap
BTierLeanTreeMirror.MMSM.MMSM_iff_infinitesimalQF_full_mass_and_null_gap.
```

The analytical QF provider, action bridge, fixed Gaussian, full-mass estimate,
and selected-representation gap remain explicit.

The evidence ledger records twelve immutable worker requests at exact source
`629af800a7277ff6b51faf4789d730a08ae3b4f5`. Terminal diagnostics were not
obtained; therefore the scoped native state remains `UNKNOWN`, not pass.

---

# 11. Bounded Turing core reduction

Source:

```text
BTierLeanTreeMirror/QUANTUM_EXCLUSION/BoundedTuringComplexity.lean
```

The generic `Coding` interface contains:

```text
compact/sector coding;
partial realization relation;
coverage by names;
a low-name predicate;
low names realizing data in a bounded core.
```

`HorizonProviders` supplies:

```text
same-horizon reach into a coded sector;
low-basis extraction from a nonempty bad-name class.
```

The first exact identity is:

```lean
horizon_failure_iff_core:
  existence of any horizon failure
    ↔ existence of a horizon failure in the bounded core.
```

Consequently:

```lean
full_iff_core:
  pointwise finite action on all data
    ↔ pointwise finite action on the bounded core.
```

The dimensional receiver is:

```lean
NSE_BOUNDED_TURING_COMPLEXITY_DIMENSIONAL.
```

It reduces an all-cell physical property to its restriction to the prescribed
core, assuming an exact PDE/action identification.

This does not prove that the names are actually `0'`-computable, that the low
predicate is the classical Low Basis predicate, or that a native NSE coding
satisfies the interfaces.

---

# 12. FRONTKNOB totality identity

For a Boolean certificate search `C(n,m,B)`, define:

```text
FrontknobTotal C := ∀ n m, ∃ B, C n m B = true.
```

A `CertificateContract` identifies existence of a successful finite budget with
uniform finite action on one coded sector.

The source proves:

```lean
full_iff_frontknob_total:
  pointwise finite action on all data
    ↔ totality of the finite certificate search.
```

This is a proposition-level equivalence. An arbitrary Lean function
`Nat → Nat → Nat → Bool` is not thereby proved recursive, executable, or bounded
on physical hardware.

The actual recursive machine, encoding semantics, and certificate verifier are
separate construction obligations.

---

# 13. QE-PDE continuation and finite-depth extinction

Source:

```text
BTierLeanTreeMirror/QUANTUM_EXCLUSION/ActionContinuation.lean
```

`ContinuationInputs` separates three directions:

```text
survival -> finite physical action;
finite physical action -> finite amplification;
finite amplification -> survival.
```

The theorem

```lean
QE_PDE_ACTION_CONTINUATION
```

proves both finite-horizon equivalences:

```text
physical action finite ↔ survival;
amplification finite ↔ survival.
```

For a sector action `S(n,m)` and finite transfer system `W(n,m,j)`, a
`TransferCalibration` supplies cofinal lower thresholds and finite upper
thresholds. The ordered sandwich yields:

```lean
sector_finite_iff_extinction:
  S(n,m) is finite ↔ ∃ j, W(n,m,j)=0.
```

The sector/global bridge is:

```lean
full_iff_sector_finite.
```

The capstone is:

```lean
NSE_FRONTKNOB_PHYSICAL_EXTINCTION:
  universal physical regularity on the smooth class
    ↔ finite-depth extinction for every horizon and sector.
```

Its inputs include the native continuation criterion, compact-sector recovery,
quantitative transfer calibration, and exact PDE readout. The theorem does not
construct those providers or the recursive transfer tree.

---

# 14. Relationship to QUANTUM_EXCLUSION and MMSM

The identities in this file occupy different logical levels:

```text
XRegular / QFB / Fourierman
  identify physical trajectory regularity with action finiteness;

InfinitesimalTime
  identifies action finiteness with the positive-time strong zero germ;

BoundedTuringComplexity / ActionContinuation
  reduce pointwise action finiteness to bounded cores or finite extinction;

QUANTUM_EXCLUSION
  converts null failure under a fixed law into probability-one physical regularity;

MMSM
  additionally requires native selected-GGH soundness and a null
  ordinary-regular-to-selected representation gap.
```

A pointwise computational totality theorem would be stronger than the
measure-one MMSM target. Conversely, measure-one MMSM does not imply totality of
a pointwise FRONTKNOB machine on every smooth datum.

---

# 15. Non-implications and evidence rules

1. `T3_X_EQ_REGULAR` does not prove that every datum belongs to `torusX`.
2. `T3_QFB_ACTION_IFF_REGULAR` does not prove the single-window action finite.
3. `Weak_Fourierman_B` is conditional on the budget of the same trajectory.
4. QFA closure theorems do not inhabit their comparison, smoothing, existence,
   or domain-transfer premises.
5. The infinitesimal-QF equivalence does not construct the native QF provider.
6. `full_iff_core` does not construct low names or a Low Basis realization.
7. `full_iff_frontknob_total` does not prove the Boolean search recursive.
8. `NSE_FRONTKNOB_PHYSICAL_EXTINCTION` does not provide the transfer
   calibration or finite extinction.
9. Pointwise regularity, zero defect under a Gaussian law, and selected-GGH
   coverage are different closure stages.
10. A submitted or in-progress native request with no request-bound terminal
    observation remains `UNKNOWN`.