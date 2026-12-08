# QNSED and whole-space QFA closure identity atlas

**Branch:** `main`  
**Classification:** `STATIC_QNSED_QFA_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** mixed and source-bound. Exact local, finite-horizon,
restart, scaling, and compactness theorems are present. A historical native WSL
receipt applies to seven named declarations at one exact source revision. The
full all-data physical QFA target remains a conditional receiver and is not
proved by the receipt or by this register.

Primary sources:

```text
PriorityBase/CanonicalIdentities/XRegular/QFBEquivalence3.lean
PriorityBase/CanonicalIdentities/XRegular/QFAEquivalence3.lean
PriorityBase/CanonicalIdentities/XRegular/QFAH1Window.lean
PriorityBase/CanonicalIdentities/XRegular/QFAFiniteHorizon.lean
PriorityBase/CanonicalIdentities/XRegular/QFAEnergyApproximation.lean
PriorityBase/CanonicalIdentities/XRegular/QFAFromQFB.lean
PriorityBase/CanonicalIdentities/XRegular/QFAMod.lean
PriorityBase/CanonicalIdentities/XRegular/QNSEDWitness.lean
PriorityBase/CanonicalIdentities/XRegular/QNSEDCompactness.lean
PriorityBase/CanonicalIdentities/XRegular/QNSEDRestartClosure.lean
PriorityBase/CanonicalIdentities/XRegular/QFACalibratedContinuation.lean
PriorityBase/CanonicalIdentities/XRegular/QNSED.lean
PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json
```

This atlas keeps four levels separate:

```text
unconditional local or finite-horizon whole-space evolution;
exact reduction and obstruction normal forms;
compactness, comparison, and tail-recovery interfaces;
the open all-data physical QFA conclusion.
```

---

## 1. Physical QFA and its nonzero-tail normal form

At one positive viscosity, define:

```lean
QFAAt nu :=
  every solenoidal finite-energy datum on R3 satisfies DatumConclusion nu.
```

For nonzero data, `NonzeroTails nu` asks for:

```text
at least one whole-space Leray-Hopf path;
for every such original path and every strict start after its physical cutoff:
  a smooth tail;
  the original-path energy equality;
  agreement of every competing future from the exact restart trace.
```

The exact normal-form theorem is:

```lean
qfaAt_iff_nonzero_tails:
  QFAAt nu <-> NonzeroTails nu.
```

The zero datum is handled by the independent exact zero-datum theorem. The
all-viscosity form is:

```lean
physicalQFA_iff_nonzero_tails.
```

This equivalence removes the zero case and exposes the actual nonzero-path
obligations. It does not construct those tails.

---

## 2. QFB budgets and the smooth-data domain-equivalence boundary

For a smooth periodic datum, define the QFB action budget

```text
qfbBudget3(nu,a)
  = sup over native cutoffs n
      action_n through the datum's own QFB time.
```

The exact periodic identity is:

```lean
nseB_iff_all_qfb_budgets_finite:
  NSE_B(nu)
    <-> every smooth periodic datum has finite qfbBudget3.
```

The periodic obstruction is therefore:

```lean
periodic_obstruction_iff_qfb_budget_top:
  PeriodicObstruction(nu)
    <-> there exists a smooth datum with qfbBudget3 = top.
```

Combining this with the H0108 obstruction reduction gives:

```lean
nseAB_iff_qfb_obstruction_transfer:
  [NSE_A(nu) <-> NSE_B(nu)]
    <->
  [WholeSpaceObstruction(nu)
     <-> exists periodic smooth datum with infinite QFB budget].
```

Equivalent refinements attach the complete PO07 tail conclusion to the same
periodic witness and locate its maximal classical lifetime at or before the
QFB cutoff:

```lean
nseAB_iff_transfer_with_qfb_tails
nseAB_iff_transfer_before_qfb_cutoff.
```

These are exact conditional normal forms. Neither directed obstruction
transfer is constructed merely by stating the equivalence.

---

## 3. Sharp H1 restart before the physical QFA cutoff

The calibrated parameter

```lean
restartParameter
```

is chosen so that the safe-restart time bound equals the sharp physical QFA
cutoff.

For every supplied nonzero-data Leray-Hopf path:

```lean
restart_before_physical_cutoff
```

constructs a `SafeH1Restart` whose time is strictly before that cutoff.

The failure of the physical datum conclusion is decomposed exactly as:

```lean
fails_iff_missing_path_or_bad_restart:
  not DatumConclusion
    <->
  [no Leray-Hopf path exists]
    or
  [one supplied path has a calibrated H1 restart before the cutoff
   and a later strict tail start where smoothness, energy equality,
   or unique future fails].
```

This is a genuine reduction of an all-data tail statement to weak existence and
the behavior of exact H1 restarts. It does not prove either remaining branch
impossible.

---

## 4. Exact periodic/whole-space clock comparison

If whole-space time `delta` corresponds to periodic time `delta/c`, the
periodic QFB cutoff covers every strict physical QFA start exactly when:

```text
27*pi^2*c*||b||_2^4 <= 64*||a||_2^4.
```

The theorem is:

```lean
periodic_cutoff_covers_qfa_iff.
```

Once the inequality holds, PO07 supplies smoothness, energy equality, and
future uniqueness at the corresponding periodic time:

```lean
periodic_tail_at_qfa_start.
```

At equal nonzero norms and the same physical clock:

```lean
qfa_cutoff_lt_periodic_of_equal_norm
```

shows that the periodic cutoff is strictly later.

This favorable cutoff comparison does not construct periodic approximations
whose full-volume limits equal a prescribed whole-space path. The QNSED
compactness and recovery layers below address that separate issue.

---

## 5. Exact local mild evolution from every H1 datum

`H1MildWindow hnu d` records:

```text
a positive duration;
a physical H1 path on the entire interval;
the exact original graph datum at elapsed time zero;
the native Duhamel fixed-point equation;
uniqueness inside a stated path ball.
```

The exact-data identity

```lean
h1_mild_initial
```

recovers the whole H1 datum by evaluating the fixed-point equation at time zero.

The local theorem is:

```lean
qfa_h1_local:
  every solenoidal H1 datum at positive viscosity
  has a nonempty H1MildWindow.
```

The stronger predicate

```lean
UniqueH1MildOn
```

packages existence and uniqueness on a prescribed interval and ball.

This is unconditional local whole-space NSE evolution for H1 data. Its duration
may depend on the datum and does not by itself give a global tail.

---

## 6. Unconditional finite-horizon QFA anchors

For every positive viscosity and every prescribed positive horizon `H`:

```lean
QFA_finite_horizon
```

constructs a positive H1 radius and one uniqueness ball such that every datum
in that radius has an exact mild solution on `[0,H+1]`, while its sharp QFA
cutoff is less than one. Thus the solution extends more than `H` units beyond
its own cutoff.

The nontriviality theorem is:

```lean
exists_nonzero_qfa_finite_horizon.
```

Hence every finite horizon admits nonzero data with a rigorous whole-space
mild evolution extending past the physical cutoff.

The radius is allowed to shrink with `H`. These theorems do not provide one
fixed nonzero datum whose evolution works for all horizons and therefore do not
prove full QFA.

---

## 7. Approximation of arbitrary energy data by nonlinear mild windows

For any solenoidal finite-energy datum, its projected heat regularizations
converge strongly in full-volume L2:

```lean
qfa_energy_heat_trace.
```

At every sufficiently small heat time, an actual nonlinear H1 mild solution
exists on a positive interval and stays within an arbitrary prescribed L2
tolerance of the original datum:

```lean
qfa_energy_approximation.
```

The positive interval may shrink with the heat time and tolerance. Therefore
this is a genuine nonlinear approximation theorem, but not a uniform
positive-time compactness theorem and not an all-data global solution.

---

## 8. Datum-only QFB transfer to localized whole-space mild windows

For one admissible periodic datum, QFB selects a single weak path valid for all
strict tail times. Every admissible path from the same datum has the same
conclusion:

```lean
qfa_from_qfb_datum.
```

The predicate `QFAFromQFBPath` includes:

```text
periodic tail energy equality;
periodic unique future;
a smooth periodic representative;
for every later slice and every physical ball,
a localized whole-space mild window whose local L2 error tends to zero
at elapsed time zero.
```

The slice, ball, and mild duration may all vary. This theorem establishes a
local physical bridge from periodic tails to whole-space mild evolution, not a
single global whole-space trajectory.

---

## 9. The QFA_mod junction

`QFA_mod` combines the periodic QFB slice with arbitrary whole-space weak paths
from the localized datum.

For each later periodic slice and ball it supplies a localized mild window and
proves:

```text
every supplied weak path and the mild path share the same strong initial trace;
zero localized data satisfy the full physical QFA conclusion;
nonzero localized data have their own calibrated native H1 mild restart
strictly before the physical cutoff;
under smooth-data A/B equivalence and periodic smooth solvability,
the same localized datum has a global finite-energy classical evolution.
```

The exact nonzero branch is:

```lean
native_mild_restart.
```

`QFA_mod` is a junction theorem. It does not identify a localized mild path with
an arbitrary whole-space weak path beyond time zero without the separate
comparison theorem.

---

## 10. Boxwise periodic witnesses and physical scaling

`QNSEDWitness.lean` constructs actual periodic QFB witnesses from arbitrary
whole-space data on chosen boxes.

The scaling theorem

```lean
rescale_classicalTail
```

shows that the parabolically rescaled periodic representative satisfies the
pointwise whole-space classical-tail contract at the original viscosity.

A `LinkedTail` retains simultaneously:

```text
the rescaled classical velocity and normalized pressure;
agreement with the original periodic weak path on the physical cell;
the periodic path's energy equality;
the periodic path's unique future.
```

The direct witness theorems are:

```lean
exists_linked_witness
exists_witness_from_datum.
```

For each box, `exists_witness_from_datum` uses one QFB path that works for all
physical times strictly beyond the converted QFA cutoff.

The box datum is the orthogonal projection of the rescaled physical field away
from periodic pressure-gradient tests and coordinate constants:

```lean
boxDatum
boxDatum_admissible
boxDatum_inner.
```

Every admissible periodic probe sees exactly the rescaled original datum at
time zero. This exact probe identity does not assert strong convergence of the
box data to the whole-space datum without an exhaustion argument.

---

## 11. Full-volume weak compactness at countably many times

Each periodic cell slice is extended by zero to an actual full-volume L2 field.
The exact energy identity is:

```lean
cellSlice_energy:
  ||cellSlice||_2^2 = physical cell energy divided by inverse side length.
```

For any countable list of nonnegative observation times, one common strictly
increasing subsequence converges weakly at every listed time:

```lean
weak_subsequence_at_times.
```

The limits retain the initial whole-space norm bound.

Choosing all periodic paths from QFB gives:

```lean
exists_linked_weak_limit.
```

This is a real diagonal compactness theorem. It does not yet prove:

```text
that the weak limits equal a prescribed whole-space evolution;
that the nonlinear transport term converges;
that accumulated dissipation converges with equality;
that regularity begins at the sharp QFA cutoff.
```

Those are recovery inputs, not consequences of weak compactness alone.

---

## 12. Translation of elapsed-time tails to the original path

The theorem

```lean
tails_of_elapsed_time
```

translates smoothness, energy equality, and unique future from a shifted path
back to the original physical trajectory while preserving the original weak
gradient and exact restart time.

Define `SubcriticalH1Tails nu` to require all three conclusions at every
positive elapsed time from every H1 datum satisfying the calibrated product
threshold.

Then:

```lean
physicalQFA_of_subcriticalH1_tails
```

proves the full physical QFA target from:

```text
whole-space weak existence for every nonzero energy datum;
SubcriticalH1Tails at every positive viscosity.
```

This is a sharp receiver: the selected restart theorem supplies the small
product and the strict-before-cutoff timing. The subcritical all-positive-time
tail theorem remains a substantive analytical input.

---

## 13. Finite H1-window comparison as the uniqueness frontier

`H1WindowWeakComparison hnu` states that every Leray–Hopf competitor with the
exact initial velocity agrees with the native H1 mild solution throughout its
finite mild window.

The continuation theorem is:

```lean
uniqueFuture_after_cutoff_of_h1_window_comparison.
```

At each positive viscosity, this finite-window weak–strong comparison implies
the complete future-uniqueness clause after every strict physical cutoff for
every supplied original weak trajectory.

The proof uses repeated common H1 windows and a reciprocal margin propagated
along the original path. The open step is therefore sharply localized:

```text
prove H1WindowWeakComparison for the actual native mild path and every
Leray-Hopf competitor from its exact trace.
```

Finite sums of smooth tests and several relative-energy ingredients are present,
but the final passage to the time-dependent mild solution is not supplied by
the comparison predicate itself.

---

## 14. Matched periodic recovery and the joint QNSED receiver

A `TailLimits` package contains:

```text
a smooth whole-space velocity and pressure;
representation of the prescribed original path;
limits of divergence, acceleration, and Laplacian terms;
kinetic-energy-drop convergence;
dissipation convergence for the original weak gradient.
```

The theorem

```lean
TailLimits.smooth_and_energy
```

recovers a smooth tail and the exact original-path energy equality.

A `MatchedTail` additionally compares the original path with a rival future
through common periodic probes. This supplies future uniqueness via the
periodic unique-future theorem.

`PeriodicRecovery nu hnu` asks for:

```text
whole-space weak existence for nonzero data;
a MatchedTail for every original path, strict tail start,
and competing future from the exact trace.
```

The joint receiver is:

```lean
physicalQFA_of_periodic_or_native_tails.
```

At every strict tail start of every supplied original path, either:

```text
matched periodic limits;
```

or

```text
native continuation from the calibrated H1 restart
```

suffice for physical QFA.

The pure periodic-recovery capstone is:

```lean
physicalQFA_of_periodic_recovery.
```

These theorems do not manufacture their recovery structures. They make the
required nonlinear, energy, gradient, and uniqueness limits explicit.

---

## 15. Exact open frontier

The present source has removed several artificial ambiguities. The remaining
routes are now explicit.

### Native-restart route

```text
whole-space weak existence for nonzero data
+ subcritical H1 tails at every positive elapsed time
----------------------------------------------------
physical QFA.
```

The main uniqueness input can be reduced further to finite H1-window
weak–strong comparison.

### Periodic-recovery route

```text
QFB box witnesses
+ one common subsequence at all required times
+ identification with the prescribed original path
+ nonlinear differential-term recovery
+ exact energy-drop and dissipation recovery
+ paired-future probe recovery
-----------------------------------------------
physical QFA.
```

### Mixed route

The two routes may be selected separately for each path and strict tail start
through `physicalQFA_of_periodic_or_native_tails`.

None of these receivers proves its load-bearing analytical packages by logical
assembly alone. Full all-data QFA remains open.

---

## 16. Historical native receipt

The repository contains:

```text
PriorityBase/CanonicalIdentities/XRegular/qfa-worker-receipt.json.
```

It records a successful WSL Leaner build at exact source revision

```text
37fdf3fe60a8f55f75f226c61307581a4bdb5058
```

with Lean `4.33.0` and the target:

```text
lake --no-cache build +XRegular.QNSED:leanArts.
```

The receipt names exactly these declarations:

```text
QFA_finite_horizon;
exists_nonzero_qfa_finite_horizon;
exists_ne_zero_physicalH1Sigma;
qfa_h1_local;
qfa_energy_approximation;
qfa_from_qfb_datum;
small_data_mild_on_horizon.
```

Its theorem audit reports only:

```text
propext;
Classical.choice;
Quot.sound.
```

This is valid historical, source-bound native evidence for those declarations.
It does not certify later revisions, every imported QNSED declaration, the
comparison/recovery provider structures, or the full physical QFA conclusion.

---

## 17. Strength classification

| Object | Class | Boundary |
|---|---|---|
| `qfaAt_iff_nonzero_tails` | `EQUIV` | Does not construct nonzero tails. |
| QFB-budget obstruction forms | `EQUIV` | Directed domain transfers remain open. |
| sharp safe restart | `EXACT` | Tail continuation and comparison remain separate. |
| `qfa_h1_local` | unconditional local theorem | Duration depends on the datum. |
| `QFA_finite_horizon` | unconditional finite-horizon theorem | Radius may shrink with the horizon. |
| energy-data approximation | `LIMIT` / local theorem | Mild intervals may shrink to zero. |
| datum-only QFB localization | `EXACT` / local bridge | Windows depend on slice and ball. |
| `QFA_mod` | junction theorem | No finite-window weak–strong comparison supplied. |
| box witnesses and scaling | `EXACT` | Strong whole-space exhaustion is separate. |
| countable-time weak compactness | `LIMIT` | Nonlinear and energy recovery remain inputs. |
| subcritical-H1 closure | `RECEIVER` | Requires all-positive-time subcritical tails. |
| calibrated comparison closure | `RECEIVER` | Requires `H1WindowWeakComparison`. |
| periodic/native mixed closure | `RECEIVER` | Requires matched limits or native restart tails. |
| full physical QFA | `TARGET` | No unconditional inhabitant established here. |

---

## 18. Evidence boundary

No assistant-local Lean, Lake, kernel audit, hashing, or theorem execution was
performed for this atlas. No worker was assigned, no compile request was
created, and no existing job was polled or restarted.

Prepared current source, exact equivalence theorems, local evolution, finite
horizons, compactness, and historical source-bound receipts are not promoted to:

```text
unconditional all-data QFA;
current-main native work pass;
final certification;
database admission;
theorem-binary publication.
```