# Petojević–Tamura coalescence provider — compatibility candidate

Source: the-omega-institute/trureturing, exact commit
431362f17f8059e5003b776357df5895d5b9cdf2, Apache-2.0.
The pinned upstream source retains its authorship and its acknowledgement
of Petojević–Tamura, arXiv:2611.39424v1, and Leen's relation-chain work.
The five-file dependency closure was inspected by reading its imports.
No explicit proof-hole or axiom declaration was found by a line-oriented
static scan; this is not a theorem-level axiom audit.

The imported source uses Lean 4.35.0 with mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. Our package remains on
Lean 4.33.0 and db584cd6d46c92f209a44c0f1c829460d327499d.
The upstream source is preserved except for local import path rewrites
and provenance comments. Its compatibility and transitive axiom footprint
are not verified here. No external binaries or foundation change.

## Exact provider connection

The upstream signed relation chain has state_tail and survival_after_burn.
For d>0, b=24 clog_2(d+1), the latter supplies

    survival(b+u,(0,d)) <= C(sqrt(b)+34)/sqrt(u), u>=1.

For t>=2(b+1), choose u=t-b. Since t+1<=2u, the bound is
at most 70 C sqrt((b+1)/(t+1)). For smaller t, survival<=1 and
t+1<=2(b+1) imply 1<=2 sqrt((b+1)/(t+1)).
The elementary clog estimate gives b+1 <=
A (1+log(2+d)), A=25+24/log(2). Thus a constant
70(C+1)sqrt(A) proves the required all-depth rate.

The upstream exceptional residue set is on Fin(2^t) and its balance
event is at the final depth t for positive integers. A balanced event
at that depth implies our existential balancedMerge by choosing j=t.
For each local bad representative r in [0,2^t), use the positive
representative 2^t+r. Local affine periodicity preserves the failure
event, and the imported residueOf returns r. This yields an injection
of the local bad set into the upstream exceptional set. Equality of
iterates and odd counts follows directly from the identical shortcut
map and finite parity sum. The exact upstream count-to-survival theorem
then supplies our BalancedCoalescenceEstimate candidate.

## Boundary

The new one-input receiver is a source candidate, not a compiled result.
It depends on the earlier full sieve and arithmetic window proof candidates
as well as the new compatibility port. It has only FixedWindowVarianceRate
as an explicit premise. The Selberg variant and RH wrapper retain their
literal variance input / implication. No AHVRPNT-alone-to-RH result,
unconditional variance theorem, absolute almost-boundedness, or Collatz
closure is asserted. The full 2026 preprint PDF was not accessible during
the source inspection; upstream code and the paper abstract are the
basis for this port, not an independent full-paper proof audit.

Earlier R5 work evidence remains scoped to its exact commit and target.
No new compiler result or request is asserted by this source update.
