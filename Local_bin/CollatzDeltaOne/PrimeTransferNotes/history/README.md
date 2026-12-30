# Earlier Collatz density calculations

These notes record stages of the analysis on 30 December 2026. For the later central estimate, the prime-transfer criteria and the distinction between checked results and paper deductions, start at the [research index](../README.md).

| Stage | Notes and calculations |
| --- | --- |
| Analytical endpoints | [Review of the passed targets](Collatz-endpoints.md) · [61 historical records](Lean-passes.csv) |
| Density | [Positive natural density](Positive-natural-density.md) · [Quantitative update](Quantitative-density-update.md) · [Combining the estimates](Delta-one-assembly.md) |
| Arithmetic | [Two reductions](Arithmetic-first.md) · [Scalar checks](Arithmetic-check.py) · [Finite minima sieve](Minima-sieve.cjs) |
| Explicit lower bounds | [Revision 7](Collatz-r7-paper.md) · [Optimization](Collatz-optimized.md) · [Shorter windows](Collatz-windows.md) · [Windows build summary](Collatz-windows-Lean.md) |

The two JSON files report source comparisons and selected theorem dependencies from the earlier work checks. The CSV lists each target at its recorded revision. The public summaries omit private job records and local machine details. Counts of passes include successful restores where indicated. These records do not certify later revisions.

From this directory the finite checks run with Python 3 and Node.js. The last Python script also requires NumPy.

~~~sh
python Arithmetic-check.py
node Minima-sieve.cjs
python Collatz-r7-check.py
python Collatz-optimized-check.py
python Collatz-windows-check.py
~~~
