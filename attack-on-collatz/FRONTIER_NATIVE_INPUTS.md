# Frontier 2026 — minimal literal receiving theorem

Source-prepared only. No native compiler pass or axiom audit is claimed.

The final internal scalar reduction reuses Chebyshev.pi_ge at natural
cutoffs. For all X>=2, the elementary inequality (X+1)^2<=3^X follows
by induction: (n+2)^2<=3(n+1)^2. Taking logarithms gives
2 log(X+1)<=X log 3, hence

  pi(X) >= (X log 2-log(X+1))/log X
        >= (log 2-(log 3)/2) X/log X
        >= (log 2-(log 3)/2) X/log(2X).

The constant is strictly positive because 3<4. This proves the
PrimeCountLower candidate without another assumed analytical input.

The exact receiving theorem is
AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_four_inputs. Its inputs
are the literal predicates BalancedCoalescenceEstimate, PrimeResidueUpper,
ShortIntervalMeanSquare and PrimeChebyshevError. No finite reindexing,
periodicity, prefix identity, generic adapter, scalar absorption or
prime-count lower premise remains in this theorem's signature.

The RH wrapper AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_frontier
instead takes actual RH, the coalescence and prime-residue inputs, and
the two explicit implications SelbergFromRH and ChebyshevFromRH.
The main arithmetic estimates are classical; the sole identified
2026 arXiv literature input is the quantitative coalescence specialization.
The full paper's exact local theorem has not been independently audited,
and the AHVRPNT sharp-reconstruction hypothesis alone is not used as RH.

These are conditional source proof candidates. A native work check
must validate the entire dependency chain and an exact theorem audit
must precede any A-Tier evidence claim. No new global axiom, sorry,
admit, local Lean/Lake/kernel execution, hash operation, or goal change.
