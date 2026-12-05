# Isolated axiomatic TPC receiving spine

Status: PREPARED / CONDITIONAL ARCHITECTURE ONLY.
The exact mathematical endpoint types and fixed-anchor definitions were
factored into ArithmeticCore.lean and FixedAnchorInterface.lean without
changing their names or bodies. The old full proof module and the first
axiomatic capstone are retained. The new receiving module does not import
the TPC finite-dual construction, QuarterFrontier, or FixedAnchor proofs;
it does still import the actual project AHVRPNT sharp-cutoff/duality
definitions and the small native prime-quarter-gap theorem.

The logical receiver requires literal SharpReconstruction, the outer
AnchorCutoffLimit, AnchorRatioLimit, and cofinal pairs. It constructs an
actual OrderedAnchor with both ordered limit statements, proves the
spectral-primality equivalence using uniqueness of the right-hand limit
and the actual von Mangoldt prime threshold, and returns the original
GP/GGH/TPC propositions.

The isolated Admitted module reuses the standing project AHVRPNT
hypothesis, but admits A1_ORDERED_CUTOFF_LIMIT and
A2_FIXED_ANCHOR_RATIO_LIMIT directly. These are the receiving conclusions
of the analytic arguments in FixedAnchor.lean, not the original
summability and window-identity premises AX01/AX02. Their derivations
remain to be checked separately. A3_COFINAL_SPECTRAL_PAIRS is the same
substantive arithmetic assumption, equivalent to TPC under A2.
No final TPC statement is itself declared as an axiom.

Native target: +AttackOnTPC.AxiomaticReceiverAdmitted:leanArts.
This is a distinct, narrower native work check, not a substitute for
verification of the full fixed-anchor analytic proof module. #print
axioms readouts are included in the authorized worker target.
No unconditional theorem, final A-Tier certification, database admission,
or change to the frozen root MMSM goal is claimed.
